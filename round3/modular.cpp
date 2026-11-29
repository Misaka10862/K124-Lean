#include <cstdint>
#include <vector>
#include <algorithm>
using i64=long long;
i64 power(i64 x,i64 n,i64 p){i64 z=1;for(;n;n>>=1,x=x*x%p)if(n&1)z=z*x%p;return z;}
extern "C" int select_rows(i64* data,int rows,int cols,i64 p,int* selected){
 std::vector<std::vector<i64>> basis(cols);int rank=0;
 for(int r=0;r<rows&&rank<cols;r++){
  std::vector<i64> v(data+r*cols,data+(r+1)*cols);
  for(int k=0;k<cols;k++)if(v[k]){
   if(basis[k].empty()){
    i64 inv=power(v[k],p-2,p);for(int j=k;j<cols;j++)v[j]=v[j]*inv%p;
    basis[k]=v;selected[rank++]=r;break;
   }
   i64 t=v[k];for(int j=k;j<cols;j++){v[j]=(v[j]-t*basis[k][j])%p;if(v[j]<0)v[j]+=p;}
  }
 }
 return rank;
}
extern "C" i64 det_mod(i64* data,int n,i64 p){
 std::vector<i64>a(data,data+n*n);i64 det=1;
 for(int k=0;k<n;k++){
  int r=k;while(r<n&&!a[r*n+k])r++;if(r==n)return 0;
  if(r!=k){for(int j=k;j<n;j++)std::swap(a[r*n+j],a[k*n+j]);det=(p-det)%p;}
  i64 u=a[k*n+k],inv=power(u,p-2,p);det=det*u%p;
  for(int i=k+1;i<n;i++)if(a[i*n+k]){
   i64 t=a[i*n+k]*inv%p;
   for(int j=k+1;j<n;j++){i64 v=(a[i*n+j]-t*a[k*n+j])%p;a[i*n+j]=v<0?v+p:v;}
   a[i*n+k]=0;
  }
 }
 return det;
}
