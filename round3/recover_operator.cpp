// Reconstruct scaled rational operators, then verify E*C = 2*B over Z.
// The verification, not modular stabilization, certifies the result.
#include <gmpxx.h>
#include <omp.h>
#include <vector>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <chrono>
#include <stdexcept>
using Z=mpz_class;using I=long long;
I power(I x,I n,I p){I v=1;for(;n;n>>=1,x=x*x%p)if(n&1)v=v*x%p;return v;}
std::vector<Z> read(const char*file,int&n){std::ifstream f(file);if(!f)throw std::runtime_error(file);f>>n;std::vector<Z>a(n*n);for(Z&x:a)f>>x;if(!f)throw std::runtime_error("truncated matrix");return a;}
std::vector<I> solve(const std::vector<Z>&E,const std::vector<Z>&B,const std::vector<Z>&D,int n,I p){
 int width=3*n;std::vector<I>a(n*width);bool failed=false;
 #pragma omp parallel for
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  a[i*width+j]=mpz_fdiv_ui(E[i*n+j].get_mpz_t(),p);
  a[i*width+n+j]=2*mpz_fdiv_ui(B[i*n+j].get_mpz_t(),p)%p;
  a[i*width+2*n+j]=2*mpz_fdiv_ui(D[i*n+j].get_mpz_t(),p)%p;
 }
 #pragma omp parallel
 {
 for(int k=0;k<n;k++){
  #pragma omp single
  {int r=k;while(r<n&&!a[r*width+k])r++;if(r==n)failed=true;
   if(!failed){if(r!=k)for(int j=k;j<width;j++)std::swap(a[r*width+j],a[k*width+j]);
    I inv=power(a[k*width+k],p-2,p);for(int j=k;j<width;j++)a[k*width+j]=a[k*width+j]*inv%p;}}
  #pragma omp for schedule(static)
  for(int i=k+1;i<n;i++)if(!failed){I t=a[i*width+k];if(t)for(int j=k+1;j<width;j++){I v=(a[i*width+j]-t*a[k*width+j])%p;a[i*width+j]=v<0?v+p:v;}a[i*width+k]=0;}
 }
 for(int k=n-1;k>=0;k--){
  #pragma omp for schedule(static)
  for(int i=0;i<k;i++)if(!failed){I t=a[i*width+k];if(t)for(int j=n;j<width;j++){I v=(a[i*width+j]-t*a[k*width+j])%p;a[i*width+j]=v<0?v+p:v;}}
 }
 }
 if(failed)return {};std::vector<I>out(2*n*n);for(int i=0;i<n;i++)for(int j=0;j<2*n;j++)out[i*2*n+j]=a[i*width+n+j];return out;
}
bool verify(const std::vector<Z>&E,const std::vector<Z>&B,const std::vector<Z>&D,const std::vector<Z>&C,int n){
 bool ok=true;int width=2*n;
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<n;i++){
  Z sum;
  for(int j=0;j<width;j++){
   sum=0;for(int k=0;k<n;k++)mpz_addmul(sum.get_mpz_t(),E[i*n+k].get_mpz_t(),C[k*width+j].get_mpz_t());
   const Z&target=j<n?B[i*n+j]:D[i*n+j-n];
   if(sum!=2*target){
    #pragma omp critical
    {ok=false;}
   }
  }
 }
 return ok;
}
int main(int argc,char**argv){try{
 if(argc!=7){std::cerr<<"usage recover E B2 B5 primes output_prefix threads\n";return 2;}
 omp_set_num_threads(std::stoi(argv[6]));int n,n2,n5;auto E=read(argv[1],n),B=read(argv[2],n2),D=read(argv[3],n5);if(n!=n2||n!=n5)throw std::runtime_error("size mismatch");
 std::ifstream primes(argv[4]);I p;Z P=1;std::vector<Z>R(2*n*n);int count=0;auto start=std::chrono::steady_clock::now();
 while(primes>>p){auto residues=solve(E,B,D,n,p);if(residues.empty()){std::cerr<<"singular E modulo "<<p<<" skipped\n";continue;}
  Z half=P/2;I Pmod=mpz_fdiv_ui(P.get_mpz_t(),p),inv=power(Pmod,p-2,p);long changes=0;
  #pragma omp parallel for reduction(+:changes)
  for(int k=0;k<2*n*n;k++){
   I rem=mpz_fdiv_ui(R[k].get_mpz_t(),p),old=rem-(R[k]>half?Pmod:0);old%=p;if(old<0)old+=p;
   if(old!=residues[k])changes++;
  }
  count++;std::cerr<<"prime "<<count<<"="<<p<<" changed entries="<<changes<<" elapsed="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
  if(changes==0&&count>2){
   std::vector<Z>C=R;for(Z&x:C)if(x>half)x-=P;
   std::cerr<<"Performing exact integer E*C=2*B checks\n";
   if(!verify(E,B,D,C,n))throw std::runtime_error("exact verification failed; no result certified");
   for(int q:{2,5}){std::ofstream out(std::string(argv[5])+"_C"+std::to_string(q)+".txt");out<<n<<"\n";for(int i=0;i<n;i++)for(int j=0;j<n;j++)out<<C[i*2*n+j+(q==5?n:0)]<<(j+1==n?'\n':' ');if(!out)throw std::runtime_error("write failed");}
   std::cerr<<"EXACT VERIFICATION PASS: both operators, denominator 2, elapsed="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";return 0;
  }
  #pragma omp parallel for
  for(int k=0;k<2*n*n;k++){I t=(residues[k]-static_cast<I>(mpz_fdiv_ui(R[k].get_mpz_t(),p)))%p;if(t<0)t+=p;t=t*inv%p;mpz_addmul_ui(R[k].get_mpz_t(),P.get_mpz_t(),t);}
  P*=static_cast<unsigned long>(p);
 }
 throw std::runtime_error("prime list exhausted, operators NOT certified");
 }catch(std::exception&e){std::cerr<<"ERROR "<<e.what()<<"\n";return 1;}}
