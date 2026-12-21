if not __debug__:raise SystemExit('optimization disables checks')
import os,sys,shutil,subprocess,resource,signal
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verdict import outcome
p=Path(sys.argv[1]).resolve();p.mkdir()
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
for f in here.iterdir():
    if f.suffix in ('.hpp','.cpp','.py','.dat'):shutil.copy(f,p)
tests=[]
def check(label,args,rc,reason,opt=False):
    env={**os.environ,'TMPDIR':str(p),'PYTHONOPTIMIZE':str(int(opt))}
    t=subprocess.run(args,env=env,cwd=p,capture_output=True,text=True)
    outcome(t,rc,reason)
    print(label,rc,reason,flush=True)
    tests.append(label)
def py(n):return [sys.executable,'-B',n+'.py']
def alter(f,a,b):
    s=(p/f).read_text()
    assert s.count(a)==1
    (p/f).write_text(s.replace(a,b))
for n in ('entry','constants'):
    check(n,py(n),0,'PASS')
    check('opt:'+n,py(n),1,'proof checks require Python without optimization',True)
s=(p/'cubic.dat').read_text()
for n,key in [('swap','assert all(l<=u'),('dup','assert [v[0]'),('fake',"assert F('.01348')"),('extra','assert all(len(v)')]:
    rows=[z.split() for z in s.splitlines()]
    if n=='swap':rows[2][9],rows[2][10]=rows[2][10],rows[2][9]
    if n=='dup':rows[2]=rows[3][:]
    if n=='fake':rows[2][9:11]=[str(2**144//100)]*2
    if n=='extra':rows[0].append('0')
    (p/'cubic.dat').write_text(''.join(' '.join(z)+'\n' for z in rows))
    reason=next(line.strip() for line in (p/'entry.py').read_text().splitlines() if key in line)
    check(n,py('entry'),1,reason)
(p/'cubic.dat').write_text(s)
alter('constants.py','assert s<q(.665)','assert s<q(.60)')
check('false bound',py('constants'),1,'assert s<q(.60)')
compile=['c++','-std=c++17','-O3','-fno-fast-math','-ffp-contract=off','proof.cpp','-o','proof']
check('ndebug',compile+['-DNDEBUG'],1,'assertions required')
check('fast',compile+['-ffast-math'],1,'fast math forbidden')
for path,old,new,reason in [('energy.hpp','dm.high() < -1.e-14','dm.high() < -1.e-11','dm.high() < -1.e-11'),('sides.hpp','++facesChecked;',';','facesChecked==112')]:
    alter(path,old,new)
    check('build '+path,compile,0,'');check(path,['./proof'],-signal.SIGABRT,reason);shutil.copy(here/path,p)
assert len(set(tests))==len(tests)==15
print('PASS 15 finite controls')
