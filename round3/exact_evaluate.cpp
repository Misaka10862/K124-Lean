// Exact evaluation of orbit polynomials on Z[omega], omega^2+omega+1=0.
// Uses conjugate pairing of lattice neighbors; no floating point arithmetic.
#include <gmpxx.h>
#include <omp.h>
#include <fstream>
#include <iostream>
#include <vector>
#include <array>
#include <chrono>
#include <stdexcept>
using Z=mpz_class;
struct C{Z a,b;};
struct Work { Z t0,t1,t2;
 void mul(C&z,const C&x,const C&y){
   if(x.b==0){mpz_mul(t0.get_mpz_t(),x.a.get_mpz_t(),y.a.get_mpz_t());mpz_mul(t1.get_mpz_t(),x.a.get_mpz_t(),y.b.get_mpz_t());z.a=t0;z.b=t1;return;}
   if(y.b==0){mpz_mul(t0.get_mpz_t(),y.a.get_mpz_t(),x.a.get_mpz_t());mpz_mul(t1.get_mpz_t(),y.a.get_mpz_t(),x.b.get_mpz_t());z.a=t0;z.b=t1;return;}
   t0=x.a*y.a;t1=x.b*y.b;t2=(x.a+x.b)*(y.a+y.b);z.a=t0-t1;z.b=t2-t0-2*t1;
 }
 // Field trace of x*y, namely 2*(x*y).a-(x*y).b.
 void traceprod(Z&z,const C&x,const C&y){t0=x.a*y.a;t1=(x.a+x.b)*(y.a+y.b);z=3*t0-t1;}
};
struct Neighbor{int mult;int a[3][3],b[3][3];};
int main(int argc,char**argv){try{
 if(argc<4){std::cerr<<"usage: exact_evaluate setup.txt probe(0|2|5) output.txt [threads]\n";return 2;}
 int probe=std::stoi(argv[2]),threads=argc>4?std::stoi(argv[4]):4;omp_set_num_threads(threads);
 std::ifstream in(argv[1]);if(!in)throw std::runtime_error("cannot read setup");
 int m,d,nmon;in>>m>>d>>nmon;
 std::vector<std::array<int,3>>mons(nmon);for(auto&a:mons)in>>a[0]>>a[1]>>a[2];
 std::vector<std::array<int,12>>pairs(d);for(auto&a:pairs)for(int&v:a)in>>v;
 std::vector<std::array<int,6>>points(d);for(auto&a:points)for(int&v:a)in>>v;
 std::vector<Neighbor>N;
 for(int z=0;z<2;z++){int q,sz;in>>q>>sz;for(int j=0;j<sz;j++){Neighbor g;in>>g.mult;for(int i=0;i<3;i++)for(int k=0;k<3;k++)in>>g.a[i][k]>>g.b[i][k];if(q==probe)N.push_back(g);}}
 if(probe==0){Neighbor id{};id.mult=1;for(int i=0;i<3;i++)id.a[i][i]=1;N.push_back(id);}
 if(N.empty())throw std::runtime_error("unsupported probe");
 std::vector<std::vector<Z>>result(d,std::vector<Z>(d));int done=0;bool failed=false;
 auto start=std::chrono::steady_clock::now();
 #pragma omp parallel for schedule(dynamic)
 for(int row=0;row<d;row++){
  Work w;C temp;Z val1,val2,v,whole;std::vector<std::vector<C>>powers(6,std::vector<C>(m+1));
  std::vector<C>X(nmon),Y(nmon);auto&acc=result[row];
  for(const Neighbor&g:N){
   for(int i=0;i<3;i++){
    long a=0,b=0,c=0,f=0;
    for(int j=0;j<3;j++){
     a+=g.a[i][j]*points[row][j];b+=g.b[i][j]*points[row][j];
     c+=(g.a[i][j]-g.b[i][j])*points[row][j+3];f-=g.b[i][j]*points[row][j+3];
    }
    powers[i][0].a=1;powers[i][0].b=0;powers[i][1].a=a;powers[i][1].b=b;
    powers[i+3][0].a=1;powers[i+3][0].b=0;powers[i+3][1].a=c;powers[i+3][1].b=f;
   }
   for(int i=0;i<6;i++)for(int j=2;j<=m;j++)w.mul(powers[i][j],powers[i][j-1],powers[i][1]);
   for(int j=0;j<nmon;j++){
    auto&a=mons[j];w.mul(temp,powers[0][a[0]],powers[1][a[1]]);w.mul(X[j],temp,powers[2][a[2]]);
    w.mul(temp,powers[3][a[0]],powers[4][a[1]]);w.mul(Y[j],temp,powers[5][a[2]]);
   }
   for(int j=0;j<d;j++){
    whole=0;
    for(int k=0;k<6;k++){int a=pairs[j][2*k],b=pairs[j][2*k+1];w.traceprod(val1,X[a],Y[b]);w.traceprod(val2,X[b],Y[a]);whole+=val1-val2;}
    acc[j]+=g.mult*whole;
   }
  }
  for(Z&v:acc){if(mpz_odd_p(v.get_mpz_t())){
   #pragma omp atomic write
   failed=true;
  }v/=2;}
  #pragma omp critical
  {done++;if(done%25==0||done==d)std::cerr<<"q="<<probe<<" rows="<<done<<"/"<<d<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";}
 }
 if(failed)throw std::runtime_error("conjugate-pair trace sum not divisible by 2");
 std::ofstream out(argv[3]);out<<d<<"\n";for(auto&row:result){for(int j=0;j<d;j++)out<<row[j]<<(j+1==d?'\n':' ');}
 if(!out)throw std::runtime_error("write failed");
 std::cerr<<"COMPLETE q="<<probe<<" dimension="<<d<<" elapsed="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}catch(std::exception&e){std::cerr<<"ERROR "<<e.what()<<"\n";return 1;}}
