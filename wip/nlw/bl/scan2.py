import sys, dfun
Nx=int(sys.argv[1])
for Ny in (3,4,5,6):
    print("full Nx",Nx,"Ny",Ny,"max ratio at g=1, q=.3,.45,.6,.8,1.1:",[round(dfun.run(q,Nx,Ny,False,1.,1,nx=24,ny=40)[0],2) for q in (.3,.45,.6,.8,1.1)],flush=True)
