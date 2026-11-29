// Exact Gaussian elimination modulo an arbitrary odd positive integer.
// Every inverted pivot is checked with gcd. Failure is reported, not ignored.
#include <gmpxx.h>
#include <omp.h>
#include <fstream>
#include <iostream>
#include <vector>
#include <chrono>
#include <stdexcept>
using Z=mpz_class;
Z modular_det(std::vector<Z>&a,int n,const Z&M,int threads){
 omp_set_num_threads(threads);Z det=1,inv;bool fail=false;int sign=1;auto start=std::chrono::steady_clock::now();
 #pragma omp parallel
 {
 Z t,prod;
 for(int k=0;k<n;k++){
  #pragma omp single
  {
   int r=k;Z g;
   if(k<n-1){for(;r<n;r++){mpz_gcd(g.get_mpz_t(),a[r*n+k].get_mpz_t(),M.get_mpz_t());if(g==1)break;}}
   if(r==n){fail=true;std::cerr<<"NO UNIT PIVOT at "<<k<<"; computation not certified\n";}
   if(!fail){
    if(r!=k){for(int j=k;j<n;j++)std::swap(a[r*n+j],a[k*n+j]);sign=-sign;}
    det*=a[k*n+k];mpz_mod(det.get_mpz_t(),det.get_mpz_t(),M.get_mpz_t());
    if(k<n-1&&!mpz_invert(inv.get_mpz_t(),a[k*n+k].get_mpz_t(),M.get_mpz_t()))fail=true;
   }
  }
  #pragma omp for schedule(static)
  for(int i=k+1;i<n;i++)if(!fail){
   t=a[i*n+k]*inv;mpz_mod(t.get_mpz_t(),t.get_mpz_t(),M.get_mpz_t());
   if(t!=0)for(int j=k+1;j<n;j++){
    prod=a[i*n+j];mpz_submul(prod.get_mpz_t(),t.get_mpz_t(),a[k*n+j].get_mpz_t());mpz_mod(a[i*n+j].get_mpz_t(),prod.get_mpz_t(),M.get_mpz_t());
   }
   a[i*n+k]=0;
  }
  #pragma omp single
  {if((k+1)%100==0||k+1==n)std::cerr<<"pivot "<<k+1<<"/"<<n<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";}
 }
 }
 if(fail)throw std::runtime_error("unit pivot search failed");if(sign<0)det=-det;mpz_mod(det.get_mpz_t(),det.get_mpz_t(),M.get_mpz_t());return det;
}
int main(int argc,char**argv){try{
 if(argc!=5&&argc!=8){std::cerr<<"usage: composite_det matrix modulus output threads\nOR: composite_det E modulus output threads B q e\n";return 2;}
 Z M;{std::ifstream f(argv[2]);f>>M;}if(M<=1)throw std::runtime_error("invalid modulus");
 std::ifstream f(argv[1]);int n;f>>n;if(!f)throw std::runtime_error("missing matrix");
 std::vector<Z>a(n*n);for(Z&x:a){f>>x;mpz_mod(x.get_mpz_t(),x.get_mpz_t(),M.get_mpz_t());}if(!f)throw std::runtime_error("truncated matrix");
 if(argc==8){
  int q=std::stoi(argv[6]),e=std::stoi(argv[7]),nb;std::ifstream b(argv[5]);b>>nb;if(nb!=n)throw std::runtime_error("matrix size mismatch");
  Z Q=q,u,v;mpz_pow_ui(u.get_mpz_t(),Q.get_mpz_t(),4*e);mpz_pow_ui(v.get_mpz_t(),Q.get_mpz_t(),2*e-2);u+=(q-1)*v+1;mpz_mod(u.get_mpz_t(),u.get_mpz_t(),M.get_mpz_t());
  for(Z&x:a){Z y;b>>y;x=x*u-y;mpz_mod(x.get_mpz_t(),x.get_mpz_t(),M.get_mpz_t());}if(!b)throw std::runtime_error("truncated B");
 }
 std::cerr<<"dimension="<<n<<" modulusdigits="<<M.get_str().size()<<"\n";
 Z det=modular_det(a,n,M,std::stoi(argv[4])),g;mpz_gcd(g.get_mpz_t(),det.get_mpz_t(),M.get_mpz_t());
 std::ofstream out(argv[3]);out<<det<<"\n";std::cerr<<"COMPLETE determinant="<<det<<"\ngcd_with_modulus="<<g<<"\n";
 }catch(std::exception&e){std::cerr<<"ERROR "<<e.what()<<"\n";return 1;}}
