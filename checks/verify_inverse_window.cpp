// Integer lower certificate for a Haar inverse Collatz slope.
// Example: g++ -O3 -fopenmp -std=c++17 verify_inverse_window.cpp && OMP_NUM_THREADS=2 ./a.out 16 5612600
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std;
using i64 = int64_t;
const int D = 10000000;
int main(int argc, char **argv) {
  int W=argc>1?atoi(argv[1]):16, target=argc>2?atoi(argv[2]):5612600;
  if(W<4||W>18||target<1||target>=D) return 1;
  int M=1;
  for(int i=0;i<W-2;i++) M*=3;
  const int K=2*M, R=K/3;
  // x in allowed states, represented by y = (2x-1)/3 modulo 3M.
  // y=3m+1 or 3m+2; i=2m or 2m+1.
  vector<int> h(K,0), next(K), means(R), jump(K), odd(K), reward(K);
  auto idx=[](int y){return 2*(y/3)+(y%3)-1;};
  #pragma omp parallel for
  for(int i=0;i<K;i++){
    int y=3*(i/2)+(i%2)+1;
    int z=(i%2)?(16*y+5)%(3*M):(4*y+1)%(3*M);
    jump[i]=idx(z);
    int r=1;
    while(((1<<r)*y%9!=4)&&((1<<r)*y%9!=7)) r++;
    if(r>4) abort();
    odd[i]=idx((((1<<r)*y-1)/3)%M);
    reward[i]=D-r*target;
  }
  for(int it=0;it<=500;it++){
    #pragma omp parallel for
    for(int i=0;i<R;i++) means[i]=h[i]+h[i+R]+h[i+2*R];
    int low=1000000000,high=-1000000000;
    #pragma omp parallel for reduction(min:low) reduction(max:high)
    for(int i=0;i<K;i++){
      int a=3*(h[jump[i]]-(i%2?4:2)*target);
      int b=means[odd[i]]+3*reward[i];
      int v=max(a,b), diff=v-3*h[i];
      low=min(low,diff);high=max(high,diff);
      // Averaging with identity to remove periodicity.
      next[i]=(3*h[i]+v+3)/6;
    }
    if(it%20==0||low>=0||high<0){
      printf("W=%d iter=%d target=%d/10000000 min=%d max=%d\n",W,it,target,low,high);fflush(stdout);
    }
    if(low>=0){
      // Independent exact verification, rebuilding successors in x coordinates.
      i64 mini=10000000000LL, maxi=-10000000000LL;
      #pragma omp parallel for reduction(min:mini) reduction(max:maxi)
      for(int i=0;i<K;i++){
         auto eligible=[](i64 x){return x%9==2||x%9==8;};
         i64 mod=9LL*M;
         i64 x=9LL*(i/2)+(i%2?8:2);
         auto get=[&](i64 w)->i64{
           w%=mod;
           if(!eligible(w)) abort();
           return h[idx(((2*w-1)/3)%(3*M))];
         };
         i64 u=2*x,t=1;
         while(!eligible(u)){u*=2;t++;}
         i64 e=3*(get(u)-t*target),o=0;
         for(int j=0;j<3;j++){
           u=(2*x-1)/3+j*(3LL*M);t=1;
           while(!eligible(u)){u*=2;t++;}
           o+=get(u)+D-t*target;
         }
         i64 v=max(e,o)-3*get(x);
         mini=min(mini,v);maxi=max(maxi,v);
      }
      printf("eligible states %d, exact scaled slack [%lld,%lld]\n",K,(long long)mini,(long long)maxi);
      return mini>=0?0:2;
    }
    if(high<0) return 3;
    int center=next[0];
    #pragma omp parallel for
    for(int i=0;i<K;i++){
      int z=next[i]-center;
      if(abs(z)>180000000) abort();
      h[i]=z;
    }
  }
  return 4;
}
