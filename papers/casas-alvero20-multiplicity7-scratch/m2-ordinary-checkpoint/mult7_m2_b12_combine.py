import ast,re
s=open('mult7_m2_b12_last.py').read()
i=s.index('phi=[rs.index(fr(x))')
exec(s[:i])
for l in open('mult7-m2-b12-double-filtered.log'):
 if l.startswith('open ') and int(l.split()[1])!=3987:print(l,end='')
for l in open('mult7-m2-b12-last.log'):
 if not l.startswith('open '):continue
 m,k,f,L,c=re.match(r'open (\d+) (\d+) (\([^)]*\)) (\[.*\]) (.*)',l).groups()
 f=ast.literal_eval(f);L=ast.literal_eval(L);n=len(f)-1
 if n==1:co=lambda x:(x[0],)
 elif n==d:co=lambda x:x
 else:
  S,co=basis(next(x[0] for x in L if x is not None and rootdeg(x[0])==n))
  assert S==f,(S,f)
 print('open',m,k,f,[None if x is None else (co(x[0]),x[1]) for x in L],c)
