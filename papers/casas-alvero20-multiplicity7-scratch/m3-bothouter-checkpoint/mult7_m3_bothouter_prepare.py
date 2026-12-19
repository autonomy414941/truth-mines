from pathlib import Path
for l in open('mult7-m3-bothouter-small-pairs.out'):
 if l.startswith('TABLE '):
  mode,d,b,c=map(int,l.split()[1:]);rows=[f"{d} {b} {c}"];continue
 if l.startswith('MOD '):rows.append(' '.join(l.split()[1:]))
 if l.startswith('ROOT '):
  i=int(l.split()[1]);rows.append(' '.join(l.split()[2:]))
  if i==12:Path(f'mult7-m3-bothouter-small-{mode}-fields.in').write_text('\n'.join(rows)+'\n')
