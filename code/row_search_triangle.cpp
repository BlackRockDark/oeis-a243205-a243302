// Triangular "Go board" of side n (row r has r+1 nodes; neighbours (r,c+-1),(r+-1,c),(r+-1,c+-1) same sign; 6-regular inside).
// min deletions so that every remaining component has <=J nodes. Rows processed from the longest (r=n-1) to the apex.
// After finishing row r, what is ahead is a triangle of side r, so cost+T(r)<=B is a valid prune.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 K; typedef unsigned long long u64;
int W,J; struct St{unsigned char l[16],s[9];};
static K enc(const St&a){int mp[16]={0};int c=0;K k=0,sz=0;for(int i=0;i<W;i++){int x=a.l[i];if(x){if(!mp[x]){mp[x]=++c;sz|=(K)a.s[x]<<(7*(c-1));}x=mp[x];}k|=(K)x<<(4*i);}return k|(sz<<64);}
static void dec(K k,St&a){for(int i=0;i<W;i++)a.l[i]=(int)(k>>(4*i))&15;K z=k>>64;for(int i=1;i<=8;i++){a.s[i]=(int)z&127;z>>=7;}}
struct H{size_t operator()(K k)const{u64 a=(u64)k,b=(u64)(k>>64);a^=b*0x9E3779B97F4A7C15ULL;a^=a>>32;a*=0xD6E8FEB86659FD93ULL;a^=a>>32;return a;}};
struct Tab{vector<K>k;vector<unsigned char>v;size_t n=0,mask;Tab(size_t c=1<<12){k.assign(c,0);v.assign(c,255);mask=c-1;}
 void put(K x,int c){if(n*10>k.size()*6)grow();size_t h=H()(x)&mask;while(v[h]!=255&&k[h]!=x)h=(h+1)&mask;if(v[h]==255){k[h]=x;v[h]=c;n++;}else if(c<v[h])v[h]=c;}
 void grow(){Tab t(k.size()*2);for(size_t i=0;i<k.size();i++)if(v[i]!=255)t.put(k[i],v[i]);swap(k,t.k);swap(v,t.v);n=t.n;mask=t.mask;}};
size_t peak;
// frontier: position c in 0..n : holds node of previous(longer) row at index c, until overwritten; new node (r,c) touches prev row nodes c and c+1, and left (r,c-1).
// new node must be stored without destroying prev[c+1]; prev[c] is no longer needed after (r,c) (used by (r,c-1) and (r,c)). so store new at c.
int run(int n,int B,const vector<int>&T){W=n;Tab cur;St z;memset(&z,0,sizeof z);cur.put(enc(z),0);
 for(int r=n-1;r>=0;r--)for(int c=0;c<=r+(0);c++){Tab nx;int ahead=T[r];bool first=(r==n-1);
  for(size_t i=0;i<cur.k.size();i++)if(cur.v[i]!=255){St a;dec(cur.k[i],a);int co=cur.v[i];
   int nb[3]={first?0:a.l[c],(!first&&c+1<n)?a.l[c+1]:0,c?a.l[c-1]:0};
   // after the last node of a row, old entry r+1 is dropped
   auto fin=[&](St&b){if(c==r&&r+1<n)b.l[r+1]=0;};
   if(co+1+ahead<=B){St b=a;b.l[c]=0;fin(b);nx.put(enc(b),co+1);}
   int s=1;int t=0;for(int q=0;q<3;q++){int x=nb[q];if(!x)continue;bool d=false;for(int p=0;p<q;p++)if(nb[p]==x)d=true;if(!d){s+=a.s[x];if(!t)t=x;}}
   if(s<=J&&co+ahead<=B){St b=a;if(!t){bool us[17]={0};for(int q=0;q<W;q++)us[a.l[q]]=1;for(t=1;us[t];t++);if(t>8){fprintf(stderr,"labels\n");exit(1);}}
    else for(int q=0;q<W;q++)if(b.l[q]&&(b.l[q]==nb[0]||b.l[q]==nb[1]||b.l[q]==nb[2]))b.l[q]=t;
    b.l[c]=t;b.s[t]=s;fin(b);nx.put(enc(b),co);}}
  swap(cur,nx);peak=max(peak,cur.n);}
 int best=255;for(size_t i=0;i<cur.k.size();i++)best=min(best,(int)cur.v[i]);return best;}
int main(int ac,char**av){int n=atoi(av[1]),lo=atoi(av[2]),hi=atoi(av[3]);int lim=ac>4?atoi(av[4]):9999;
 for(J=lo;J<=hi;J++){peak=0;auto t0=chrono::steady_clock::now();vector<int>T(n+1,0);int B=0;bool ex=true;
  for(int m=1;m<=n;m++){B=T[m-1];while(1){if(m==n&&B+J>lim){ex=false;break;}int r=run(m,B,T);if(r<=B)break;B++;}T[m]=B;}
  printf("tri n=%d J=%d T%s%d J+T%s%d peak %zu t=%.1f |",n,J,ex?"=":">=",B,ex?"=":">=",B+J,peak,chrono::duration<double>(chrono::steady_clock::now()-t0).count());for(int m=1;m<n;m++)printf(" %d",T[m]);puts("");fflush(stdout);}}
