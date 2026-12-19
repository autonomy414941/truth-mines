#include <flint/nmod_mat.h>
#include <iostream>
int main(int argc,char**argv){
 if(argc!=2)return 2;
 int n=std::stoi(argv[1]);nmod_mat_t A;nmod_mat_init(A,n,n,19);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){int x=std::cin.get();if(x<0||x>=19)return 3;nmod_mat_entry(A,i,j)=x;}
 if(std::cin.get()!=-1)return 4;std::cout<<nmod_mat_rank(A)<<"\n";
}
