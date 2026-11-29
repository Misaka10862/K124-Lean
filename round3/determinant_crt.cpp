// Exact modular determinants. BLAS sums are integers with rigorous |sum|<2^53.
// Each determinant is reconstructed beyond an integer spectral upper bound.
#include <gmpxx.h>
#include <omp.h>
#include <vector>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <chrono>
#include <stdexcept>
#include <cmath>
#include <array>
using Z=mpz_class;using I=long long;
extern "C" void scipy_cblas_dgemm(int,int,int,int,int,int,double,const double*,int,const double*,int,double,double*,int);
extern "C" void scipy_openblas_set_num_threads(int);
I power(I x,I n,I p){I v=1;for(;n;n>>=1,x=x*x%p)if(n&1)v=v*x%p;return v;}
I mod(I x,I p){x%=p;return x<0?x+p:x;}
I blocked(std::vector<double>&a,int n,I p){
 if(p>=(1<<23))throw std::runtime_error("exact BLAS bound violated");
 I det=1;const int BS=32;
 for(int k=0;k<n;k+=BS){int end=std::min(n,k+BS);
  for(int j=k;j<end;j++){
   int r=j;while(r<n&&a[r*n+j]==0)r++;if(r==n)return 0;
   if(r!=j){for(int h=k;h<n;h++)std::swap(a[r*n+h],a[j*n+h]);det=mod(-det,p);}
   // Apply the already computed part of this panel to its new pivot row.
   for(int h=end;h<n;h++){double v=a[j*n+h];for(int t=k;t<j;t++)v-=a[j*n+t]*a[t*n+h];a[j*n+h]=mod(static_cast<I>(v),p);}
   I u=static_cast<I>(a[j*n+j]),inv=power(u,p-2,p);det=det*u%p;
   for(int i=j+1;i<n;i++){
    I t=static_cast<I>(a[i*n+j])*inv%p;a[i*n+j]=t;
    if(t)for(int h=j+1;h<end;h++)a[i*n+h]=mod(static_cast<I>(a[i*n+h])-t*static_cast<I>(a[j*n+h]),p);
   }
  }
  int size=n-end;
  if(size){
   scipy_cblas_dgemm(101,111,111,size,size,end-k,-1.0,&a[end*n+k],n,&a[k*n+end],n,1.0,&a[end*n+end],n);
   for(int i=end;i<n;i++)for(int j=end;j<n;j++)a[i*n+j]=mod(static_cast<I>(a[i*n+j]),p);
  }
 }
 return det;
}
I simple(std::vector<I>a,int n,I p){I det=1;for(int k=0;k<n;k++){
 int r=k;while(r<n&&!a[r*n+k])r++;if(r==n)return 0;
 if(r!=k){for(int j=k;j<n;j++)std::swap(a[r*n+j],a[k*n+j]);det=mod(-det,p);}
 I u=a[k*n+k],inv=power(u,p-2,p);det=det*u%p;
 for(int i=k+1;i<n;i++){I t=a[i*n+k]*inv%p;if(t)for(int j=k+1;j<n;j++)a[i*n+j]=mod(a[i*n+j]-t*a[k*n+j],p);}
 }return det;}
std::vector<Z> read(const char*f,int&n){std::ifstream in(f);if(!in)throw std::runtime_error(f);in>>n;std::vector<Z>a(n*n);for(Z&x:a)in>>x;if(!in)throw std::runtime_error("truncated matrix");return a;}
I residue(const std::vector<Z>&C,int n,const Z&twou,I p,bool check){
 std::vector<double>a(n*n);I u=mpz_fdiv_ui(twou.get_mpz_t(),p);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)a[i*n+j]=mod((i==j?u:0)-static_cast<I>(mpz_fdiv_ui(C[i*n+j].get_mpz_t(),p)),p);
 if(check){std::vector<I>b(a.begin(),a.end());I x=simple(b,n,p),y=blocked(a,n,p);if(x!=y)throw std::runtime_error("independent determinant algorithms disagree");return y;}
 return blocked(a,n,p);
}
int main(int argc,char**argv){try{
 if(argc!=7){std::cerr<<"usage det_crt C2 C5 primes e output_prefix threads\n";return 2;}
 scipy_openblas_set_num_threads(1);omp_set_num_threads(std::stoi(argv[6]));int n,n5,e=std::stoi(argv[4]);auto C2=read(argv[1],n),C5=read(argv[2],n5);if(n!=n5)throw std::runtime_error("size mismatch");
 std::ifstream pin(argv[3]);std::vector<I>primes;I p;while(pin>>p)primes.push_back(p);
 std::array<Z,2>u,bound;std::array<int,2>num;std::array<int,2>q={2,5};
 for(int j=0;j<2;j++){
  Z Q=q[j],a,b;mpz_pow_ui(a.get_mpz_t(),Q.get_mpz_t(),4*e);mpz_pow_ui(b.get_mpz_t(),Q.get_mpz_t(),2*e-2);u[j]=2*(a+(q[j]-1)*b+1);
  Z upper=u[j]+2*(q[j]*q[j]*q[j]*q[j]+q[j])*b;mpz_pow_ui(bound[j].get_mpz_t(),upper.get_mpz_t(),n);
  Z product=1;num[j]=0;while(product<=2*bound[j]){if(num[j]>=static_cast<int>(primes.size())-3)throw std::runtime_error("not enough primes");product*=static_cast<unsigned long>(primes[num[j]++]);}
  std::cerr<<"q="<<q[j]<<" dimension="<<n<<" boundbits="<<mpz_sizeinbase(bound[j].get_mpz_t(),2)<<" reconstruction primes="<<num[j]<<"\n";
 }
 int jobs=std::max(num[0],num[1])+2,done=0;std::vector<I>r2(jobs,-1),r5(jobs,-1);auto start=std::chrono::steady_clock::now();bool error=false;
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<jobs;i++){
  try{if(i<num[0]+2)r2[i]=residue(C2,n,u[0],primes[i],i<2);if(i<num[1]+2)r5[i]=residue(C5,n,u[1],primes[i],i<2);}
  catch(...){
   #pragma omp critical
   {error=true;}
  }
  #pragma omp critical
  {done++;if(done%250==0||done==jobs)std::cerr<<"completed prime positions="<<done<<"/"<<jobs<<" elapsed="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";}
 }
 if(error)throw std::runtime_error("modular determinant check failed");
 for(int j=0;j<2;j++){
  auto&r=j==0?r2:r5;Z value=0,P=1;
  for(int i=0;i<num[j];i++){
   I p=primes[i],pm=mpz_fdiv_ui(P.get_mpz_t(),p),vm=mpz_fdiv_ui(value.get_mpz_t(),p);I t=mod(r[i]-vm,p)*power(pm,p-2,p)%p;
   mpz_addmul_ui(value.get_mpz_t(),P.get_mpz_t(),t);P*=static_cast<unsigned long>(p);
  }
  if(value<=0||value>bound[j]||P<=2*bound[j])throw std::runtime_error("CRT value outside proved interval");
  for(int i=num[j];i<num[j]+2;i++)if(mpz_fdiv_ui(value.get_mpz_t(),primes[i])!=r[i])throw std::runtime_error("unused-prime check failed");
  std::ofstream out(std::string(argv[5])+"_W"+std::to_string(q[j])+".txt");out<<value<<"\n";
  std::ofstream cert(std::string(argv[5])+"_residues"+std::to_string(q[j])+".txt");cert<<"q "<<q[j]<<" dimension "<<n<<" reconstruction "<<num[j]<<" checks 2\n";for(int i=0;i<num[j]+2;i++)cert<<primes[i]<<" "<<r[i]<<"\n";
  std::cerr<<"CERTIFIED W"<<q[j]<<" digits="<<value.get_str().size()<<" elapsed="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
 }
 }catch(std::exception&e){std::cerr<<"ERROR "<<e.what()<<"\n";return 1;}}
