// Minimum number of deleted cells in an m x w grid so that every remaining 4-connected component has <= J cells.
// v2: boards m x w with m<w are computed transposed (narrower profile). usage: dp2 n Jlo Jhi [limit]
// Broken-profile dynamic programme. usage: dp w mmax Jlo Jhi [limit=total i+J allowed at mmax]
// For each J prints F(m), m=1..mmax. Pruning: cost so far + F(rows still completely ahead) <= budget.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 K; typedef unsigned long long u64;
int W,J;
struct St{ unsigned char l[14]; unsigned char s[9]; };
static K enc(const St&a){ // canonical relabel; labels 4 bits, sizes 7 bits
  int map_[16]={0};int c=0;K k=0;K sz=0;
  for(int i=0;i<W;i++){int x=a.l[i];if(x){if(!map_[x]){map_[x]=++c;sz|=(K)a.s[x]<<(7*(c-1));}x=map_[x];}k|=(K)x<<(4*i);}
  return k|(sz<<56);}   // W<=14 ; up to 7 components on 14 cells (non-adjacent) -> 49 bits
static void dec(K k,St&a){for(int i=0;i<W;i++)a.l[i]=(int)(k>>(4*i))&15;K z=k>>56;for(int i=1;i<=8;i++){a.s[i]=(int)z&127;z>>=7;}}
struct H{size_t operator()(K k)const{u64 a=(u64)k,b=(u64)(k>>64);a^=b*0x9E3779B97F4A7C15ULL;a^=a>>32;a*=0xD6E8FEB86659FD93ULL;a^=a>>32;return a;}};
struct Tab{vector<K>k;vector<unsigned char>v;size_t n=0,mask;Tab(size_t c=1<<12){k.assign(c,0);v.assign(c,255);mask=c-1;}
 void put(K x,int c){if(n*10>k.size()*6)grow();size_t h=H()(x)&mask;while(v[h]!=255&&k[h]!=x)h=(h+1)&mask;if(v[h]==255){k[h]=x;v[h]=c;n++;}else if(c<v[h])v[h]=c;}
 void grow(){Tab t(k.size()*2);for(size_t i=0;i<k.size();i++)if(v[i]!=255)t.put(k[i],v[i]);swap(k,t.k);swap(v,t.v);n=t.n;mask=t.mask;}};
size_t peak;
// returns true and best cost if m x W doable with cost<=B
int run(int m,int B,const vector<int>&F){
  Tab cur;St z;memset(&z,0,sizeof z);cur.put(enc(z),0);
  for(int r=0;r<m;r++)for(int c=0;c<W;c++){
    Tab nx;int ahead=F[m-1-r];
    for(size_t i=0;i<cur.k.size();i++)if(cur.v[i]!=255){
      St a;dec(cur.k[i],a);int co=cur.v[i];
      int u=a.l[c],l=c?a.l[c-1]:0;
      if(co+1+ahead<=B){St b=a;b.l[c]=0;nx.put(enc(b),co+1);}
      int s=1+(u?a.s[u]:0)+((l&&l!=u)?a.s[l]:0);
      if(s<=J&&co+ahead<=B){St b=a;int t=u?u:(l?l:0);if(!t){t=8;bool us[16]={0};for(int q=0;q<W;q++)us[a.l[q]]=1;for(t=1;us[t];t++);if(t>8){t=8;fprintf(stderr,"labels\n");exit(1);}}
        if(u&&l&&l!=u)for(int q=0;q<W;q++)if(b.l[q]==l)b.l[q]=u;
        b.l[c]=t;b.s[t]=s;nx.put(enc(b),co);}
    }
    swap(cur,nx);peak=max(peak,cur.n);
  }
  int best=255;for(size_t i=0;i<cur.k.size();i++)best=min(best,(int)cur.v[i]);return best;}

map<pair<int,int>,int> memo; // (rows,width), width<=rows
int val(int m,int w,int lim){ // lim: stop when B+J>lim (returns B, a lower bound) 
  if(m==0)return 0; if(w>m)swap(m,w); auto it=memo.find({m,w}); if(it!=memo.end())return it->second;
  vector<int>F(m+1,0); for(int q=1;q<m;q++)F[q]=val(q,w,9999);
  int B=F[m-1],r;
  while(1){ if(B+J>lim){return B;} int sw=W; W=w; r=run(m,B,F); W=sw; if(r<=B)break; B++; }
  memo[{m,w}]=r; return r;}
int main(int ac,char**av){int n=atoi(av[1]),lo=atoi(av[2]),hi=atoi(av[3]);int lim=ac>4?atoi(av[4]):9999;
 for(J=lo;J<=hi;J++){peak=0;memo.clear();auto t=chrono::steady_clock::now();int r=val(n,n,lim);bool ex=memo.count({n,n});
  printf("n=%d J=%d F%s%d J+F%s%d peak %zu t=%.1f |",n,J,ex?"=":">=",r,ex?"=":">=",r+J,peak,chrono::duration<double>(chrono::steady_clock::now()-t).count());
  for(int m=1;m<n;m++)printf(" %d",val(n,m,9999));puts("");fflush(stdout);}}
