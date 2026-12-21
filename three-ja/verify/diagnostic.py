"""Instrument a disposable copy of finite/ to explain bin 0."""
if not __debug__:
    raise SystemExit("optimization disables checks")
import sys, subprocess, os, shutil
from pathlib import Path
base=Path(__file__).resolve().parent
dest=Path(sys.argv[1]).resolve()
dest.mkdir()
os.environ['TMPDIR']=str(dest)
for name in ('proof.cpp','end.hpp','energy.hpp','estimate.hpp','poly.hpp','sides.hpp'):
    shutil.copyfile(base/'finite'/name,dest/name)
h=dest/'energy.hpp'
before=h.read_text()
marker='ratio=max(ratio,dm.high());'
assert before.count(marker)==1
h.write_text(before.replace(marker,r'''
      if(!lb){
        double s[6]={};
        for(int i=1;i<Size;i++)s[deg[i]]+=abs(dm.a[i]);
        fprintf(stderr,"part %d mid %.12g radius %.12g degree1..5",j,dm.mid(),dm.r);
        for(int k=1;k<=5;k++)fprintf(stderr," %.12g",s[k]);
        fprintf(stderr," upper %.12g in %.12g out %.12g\n",dm.high(),en.r,en1.r);
      }
      '''+marker))
subprocess.run(['c++','-std=c++17','-Wall','-Wextra','-ffp-contract=off','-fno-fast-math','-O3','proof.cpp','-o','diagnose'],cwd=dest,check=True)
r=subprocess.run(['./diagnose'],cwd=dest,check=True,capture_output=True)
assert (dest/'chart.txt').read_bytes()==(base/'chart.txt').read_bytes()
assert r.stdout==(base/'finite/result.log').read_bytes()
rows=r.stderr.decode().splitlines()
assert len(rows)==4 and all(row.startswith(f'part {i} mid ') for i,row in enumerate(rows))
print(*rows,sep='\n')
