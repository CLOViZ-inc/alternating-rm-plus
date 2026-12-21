if not __debug__:raise SystemExit('optimization disables checks')
import subprocess,os,sys,resource,signal
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verdict import outcome
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
p=Path(sys.argv[1])
s=(p/'chart.txt').read_text()
if s!=Path(__file__).with_name('chart.txt').read_text():raise ValueError('wrong input')
def fail(args,rc,reason,op=False):
    r=subprocess.run(args,input='',env={**os.environ,'PYTHONOPTIMIZE':str(int(op))},cwd=p,capture_output=True,text=True)
    outcome(r,rc,reason)
    print(args[-1],rc,reason)
try:
    fail([sys.executable,'-B','exit.py'],1,'optimization disabled',True)
    fail(['./exit'],-signal.SIGABRT,'cin>>l>>h')
    r=s.splitlines()
    for rows,reason in [(r[:-1],'assert not pool'),(r[:-1]+[r[0]],'KeyError: (0, 0, 0)'),([r[0]+' 0']+r[1:],'pool.remove((i,j,k));assert len(b)==9')]:
        (p/'chart.txt').write_text('\n'.join(rows)+'\n')
        fail([sys.executable,'-B','exit.py'],1,reason)
finally:(p/'chart.txt').write_text(s)
print('PASS 5 limit controls')
