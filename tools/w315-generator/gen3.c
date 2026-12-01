// Tree generator mirroring the W315 engine. Output: tree file with preorder split nodes.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N 218
#define W 4
typedef struct { uint64_t c[W], r[W]; } S;   // c: candidate (not red), r: red
static uint64_t rowm[2000][W]; static int nrows;
static inline int pc(const uint64_t*a,const uint64_t*b){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a[i]&b[i]);return s;}
static inline int any(const uint64_t*a,const uint64_t*b){for(int i=0;i<W;i++)if(a[i]&b[i])return 1;return 0;}
static inline int tb(const uint64_t*a,int p){return (a[p>>6]>>(p&63))&1;}
static inline void sb(uint64_t*a,int p){a[p>>6]|=1ULL<<(p&63);}
static inline void cb(uint64_t*a,int p){a[p>>6]&=~(1ULL<<(p&63));}
static void add_red(S*s,int p){
  for(int q=0;q<N;q++) if(tb(s->r,q)){ int x=2*p-q; if(x>=0&&x<N) cb(s->c,x); x=2*q-p; if(x>=0&&x<N) cb(s->c,x); if(!((p+q)&1)) cb(s->c,(p+q)/2); }
  sb(s->r,p); cb(s->c,p);
}
static double WT[64];
// propagate; returns 0 conflict / 1 open (score filled) ; *steps = number of forced steps
static int prop(S*s,double*score,int*steps){
  *steps=0;
  for(;;){
    int forced=-1, open=0;
    for(int r=0;r<nrows;r++){ if(any(s->r,rowm[r])) continue; int k=pc(s->c,rowm[r]);
      if(k==0) return 0; if(k==1){ for(int i=0;i<W;i++){uint64_t m=s->c[i]&rowm[r][i]; if(m){forced=i*64+__builtin_ctzll(m);break;}} break;} open=1; }
    if(forced>=0){ add_red(s,forced); (*steps)++; continue; }
    if(!open){ fprintf(stderr,"SAT reached!\n"); exit(2); }
    for(int i=0;i<N;i++)score[i]=0;
    for(int r=0;r<nrows;r++){ if(any(s->r,rowm[r])) continue; int k=pc(s->c,rowm[r]); double w=WT[k];
      for(int i=0;i<W;i++){uint64_t m=s->c[i]&rowm[r][i]; while(m){int b=__builtin_ctzll(m); score[i*64+b]+=w; m&=m-1;}} }
    return 1;
  }
}
// preorder split nodes
typedef struct { S entry; uint8_t pt; uint8_t depth; int32_t size; int32_t maxfuel; int32_t asz; int32_t pad; } Node;
static Node*nd; static long nn, cap;
// returns number of splits in subtree; *fuel = max verifyWith steps along a path (counting steps)
static int dfs(S*s,int depth,int*fuel){
  S t=*s; double score[N]; int steps;
  if(!prop(&t,score,&steps)){ *fuel=steps+1; return 0; }
  int best=-1; double bs=-1; for(int p=0;p<N;p++) if(tb(t.c,p)&&score[p]>bs){bs=score[p];best=p;}
  if(nn>=cap){cap=cap?cap*2:1<<20; nd=realloc(nd,cap*sizeof(Node));}
  long me=nn++; nd[me].entry=*s; nd[me].pt=best; nd[me].depth=depth>255?255:depth;
  S u=t; add_red(&u,best); int f1; int a=dfs(&u,depth+1,&f1);
  S w=t; cb(w.c,best); int f2; int b=dfs(&w,depth+1,&f2);
  nd[me].size=1+a+b; nd[me].asz=a; int f=(f1>f2?f1:f2)+steps+1; nd[me].maxfuel=f; *fuel=f;
  return 1+a+b;
}
int main(int argc,char**argv){
  for(int d=1;d<=15;d++) for(int a=0;a+14*d<N;a++){ memset(rowm[nrows],0,sizeof rowm[0]); for(int t=0;t<15;t++) sb(rowm[nrows],a+t*d); nrows++; }
  for(int k=0;k<64;k++){WT[k]=1; for(int j=k;j<16;j++) WT[k]*=3;}
  int p=atoi(argv[1]);
  S s; memset(&s,0,sizeof s); for(int i=0;i<N;i++) sb(s.c,i);
  // argv: p out r108(R/B) end(R/B) [assumptions...]
  char r108=argv[3][0], endc=argv[4][0];
  for(int i=109;i<p;i++) cb(s.c,i);
  if(r108=='R') add_red(&s,108); else cb(s.c,108);
  add_red(&s,p);
  if(endc=='R') add_red(&s,217); else cb(s.c,217);
  for(int k=5;k<argc;k++){ int x; char col; sscanf(argv[k],"%d%c",&x,&col); if(col=='R') add_red(&s,x); else cb(s.c,x); }
  int fuel; int tot=dfs(&s,0,&fuel);
  fprintf(stderr,"p=%d splits=%d nodes=%ld maxfuel=%d\n",p,tot,nn,fuel);
  FILE*f=fopen(argv[2],"wb"); fwrite(&nn,sizeof nn,1,f); fwrite(nd,sizeof(Node),nn,f); fclose(f);
}
