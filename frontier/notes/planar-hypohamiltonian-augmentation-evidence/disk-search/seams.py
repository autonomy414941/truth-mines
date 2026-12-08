import json,sys,itertools,subprocess
import networkx as nx
data=json.load(open('seeds.json'))
def graph(key):return nx.from_dict_of_lists(dict(enumerate(data[key])))
def faces(g):
 p,e=nx.check_planarity(g)
 if not p: raise ValueError('non-planar')
 h=set()
 return [e.traverse_face(u,v,h) for u,v in e.edges if (u,v) not in h]
def host(g,ports):
 vs=sorted(g); labels={v:i for i,v in enumerate(vs)}
 return ' '.join(map(str,[len(g),len(g.edges),len(ports)]+[labels[v] for v in ports]+[labels[v] for edge in g.edges for v in edge]))
def hosts(k):
 g=graph('51085'); rim=max(faces(g),key=len)
 base={v for v in g if g.degree(v)==2}
 for others in itertools.combinations([v for v in rim if v not in base],k-len(base)):
  pts=base|set(others);yield host(g,[v for v in rim if v in pts])
def patches(k,h):

 for line in subprocess.Popen(['./plantri','-P%dc2m2a'%k,str(k+h)],stdout=subprocess.PIPE,text=True).stdout:
  adj=[[ord(c)-97 for c in s] for s in line.split()[1].split(',')]
  a,b=0,1
  choices=[]
  for direction in [-1,1]:
   a,b=0,1; face=[]
   while (a,b)!=(0,1) or not face:
    face.append(a);a,b=b,adj[b][(adj[b].index(a)+direction)%len(adj[b])]
   if len(face)==k:choices.append(face)
  for face in choices:
   order=face+[v for v in range(k+h) if v not in face]
   edges=[(v,w) for v in range(k+h) for w in range(v+1,k+h) if order[w] in adj[order[v]]]
   yield ' '.join(map(str,[len(edges)]+[u for e in edges for u in e]))
if __name__=='__main__':
 out=hosts(int(sys.argv[2])) if sys.argv[1]=='hosts' else patches(*map(int,sys.argv[2:]))
 for row in out:print(row)
