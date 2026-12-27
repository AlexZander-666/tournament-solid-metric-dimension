import pathlib,re
print('import Theorem\nset_option pp.fullNames true')
print('example : Solid.Claim := Solid.result\nexample : Solid.Growth := Solid.growth')
for file in sorted(pathlib.Path().glob('*.lean')):
 ns=[]
 for line in file.read_text().splitlines():
  if line.startswith('namespace '): ns.append(line.split()[1])
  if line.startswith('end '): ns.pop()
  m=re.match(r'^(?:@\[simp\] )?(theorem|def|abbrev|inductive) ([\w.]+)',line)
  if not m: continue
  name='.'.join(ns+[m[2]])
  print('#check @'+name)
  if m[1]!='theorem': print('#print '+name)
  print('#print axioms '+name)
