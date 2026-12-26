default(parisizemax,2000000000);
default(parisize,320000000);
ee=[ellinit([0,0,0,-1,0]),ellinit([0,0,0,-25,0]),ellinit([0,0,0,-34^2,0]),ellinit([0,1,1,-2,0]),ellinit([0,0,1,-7,6])];
for(i=1,#ee,print(ellglobalred(ee[i])[1]," ",ellanalyticrank(ee[i])))
n=1000000;
a=vector(#ee,i,ellan(ee[i],n));
forprime(p=2,n,print(p," ",a[1][p]," ",a[2][p]," ",a[3][p]," ",a[4][p]," ",a[5][p]));
quit
