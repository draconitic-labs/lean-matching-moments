#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Z=long long;
struct Node{
 Z s0=0,s1=0,a2=0,b2=0;
};
mt19937 rng;
int n,A[32],perm[32],N,ways;
long long total,hit0,hit1,hit2,hit3,mixed;
array<Node,257> H;
void rec(int m,int h,int a,int b,int sign){
 int i=popcount(unsigned(m));
 if(i==n){
    ++ways;
    auto &v=H[h]; v.s0+=sign;v.s1+=sign*a;
    v.a2+=sign*b;v.b2+=sign*a*a;
    return;
 }
 int s=i%2?1:-1;
 int u=A[i]&~m;
 for(;u;u&=u-1){
    int j=countr_zero(unsigned(u));
    rec(m|(1<<j),h+(i%2?j:0),a+s*i*j,b+s*(i*(i-1)/2)*j,(__builtin_parity(m>>(j+1))?-1:1)*sign);
 }
}
void check(){
 ++total;
 ways=0;fill_n(H.begin(),N+1,Node{});
 rec(0,0,0,0,1);
 assert(ways>0);
 for(int h=0;h<=N;++h)if(H[h].s0){++hit0;return;}
 for(int h=0;h<=N;++h)if(H[h].s1){++hit1;return;}
 int na=0,nb=0,dim=0;
 for(int h=0;h<=N;++h){na+=H[h].a2!=0;nb+=H[h].b2!=0;dim+=H[h].b2?2:H[h].a2?1:0;}
 if(na||nb)++hit2;else ++hit3;
 if(na&&nb){
    ++mixed;
    cout<<"mixed "<<n<<" number "<<total<<" ways "<<ways<<" dim "<<dim<<" / "<<N<<" [";
    for(int i=0;i<n;i++)cout<<A[i]<<",";
    cout<<"]"<<endl;
 }
}
int main(int argc,char**argv){
 assert(argc==5);n=atoi(argv[1]);assert(n>=3&&n<=12);N=n*(n-1)/2;
 int it=atoi(argv[2]),hi=atoi(argv[3]);rng.seed(atoi(argv[4]));
 assert(it>0&&hi>=1&&hi<=100);
 for(int i=0;i<n;i++)perm[i]=i;
 for(int t=0;t<it;t++){
   shuffle(perm,perm+n,rng);
   int cutoff=1+rng()%hi;
   for(int i=0;i<n;i++){
     A[i]=1<<perm[i];
     for(int j=0;j<n;j++)if(int(rng()%100)<cutoff)A[i]|=1<<j;
   }
   check();
 }
 cout<<"total "<<n<<" "<<total<<" z "<<hit0<<" "<<hit1<<" "<<hit2<<" "<<hit3<<" mixed "<<mixed<<endl;
}
