"""Negative controls for the certificate and for the verdict function."""
if not __debug__:
    raise SystemExit("optimization disables checks")
from pathlib import Path
import resource,shutil,subprocess,sys,os,signal
from verdict import outcome,Misclassification
root=Path(__file__).resolve().parent
work=Path(sys.argv[1]).resolve()
fresh=Path(sys.argv[2]).resolve()
work.mkdir()
os.environ.update(TMPDIR=str(work),LC_ALL='C')
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
tests=[]
def save(name,kind,rc,reason):
    assert name not in tests
    tests.append(name)
    print(name,kind,rc,reason,flush=True)
def run(name,args,rc,why,stdin='',opt=False):
    env=dict(os.environ,PYTHONOPTIMIZE=str(int(opt)))
    r=subprocess.run(args,cwd=work,env=env,input=stdin,text=True,capture_output=True)
    outcome(r,rc,why)
    save(name,'confirmed' if not rc else 'rejected',rc,why)
def once(s,a,b):
    assert s.count(a)==1
    return s.replace(a,b)
for p in [*root.glob('*.hpp'),root/'tube.cpp',root/'proof.cpp',root/'bounds.py']:
    shutil.copyfile(p,work/p.name)
# These are real subprocesses. Even a matching expected diagnostic must not
# override a false success message, on either output channel.
marker='verified 4 sides and 1 transverse inequality including metric motion'
why='optimization disables checks'
for name,msg,stream,error,rc,expected in [
 ('false stdout',marker,'stdout',why,1,('success marker','stdout')),
 ('false stderr',marker,'stderr',why,1,('success marker','stderr')),
 ('pass stdout','PASS','stdout',why,1,('success marker','stdout')),
 ('pass stderr','PASS','stderr',why,1,('success marker','stderr')),
 ('unrelated','','stdout','unrelated failure',1,('cause',why)),
 ('unrelated marker',marker,'stdout','unrelated failure',1,('success marker','stdout')),
 ('wrong status','','stdout',why,2,('status',2)),
 ('unexpected success','','stdout',why,0,('status',0))]:
    fake=f'import sys;print({msg!r},file=sys.{stream});print({error!r},file=sys.stderr);sys.exit({rc})'
    r=subprocess.run([sys.executable,'-c',fake],cwd=work,text=True,capture_output=True)
    try: outcome(r,1,why)
    except Misclassification as e:
        if e.args[0][:2]!=expected:raise
    else: raise RuntimeError(('invalid test accepted',name))
    save(name,'invalid-control-blocked',rc,expected[0])
# Exercise the real signal case as well. A SIGABRT with the wrong assertion
# must not satisfy the same negative control.
for label,stream,message,expected in [
    ('abort wrong cause','stderr','Assertion failed: unrelated','cause'),
    ('abort after stdout','stdout',marker,'success marker'),
    ('abort after stderr','stderr',marker,'success marker')]:
    fake=f'import os,sys;print({message!r},file=sys.{stream},flush=True);os.abort()'
    r=subprocess.run([sys.executable,'-c',fake],cwd=work,text=True,capture_output=True)
    try: outcome(r,-signal.SIGABRT,'checked==4&&faceMask==3')
    except Misclassification as e:
        if e.args[0][0]!=expected:raise
    else: raise RuntimeError(('invalid abort accepted',label))
    save(label,'invalid-control-blocked',r.returncode,expected)
assert len(tests)==11
for item in ['bounds.py','gaps.py','diagnostic.py','verdict.py','test.py','prefix/src/guards.py','finite/entry.py','finite/constants.py']:
    run('opt:'+item,[sys.executable,'-B',str(root/item)],1,'proof checks require Python without optimization' if '/' in item else why,opt=True)
for item in ['run.sh','all.sh','prefix/run.sh','finite/run.sh','limit/run.sh']:
    run('opt:'+item,['sh',str(root/item),'absent'],64,why,opt=True)
    assert not (work/'absent').exists()
def compile(source,*extra):
    return ['c++','-std=c++17','-ffp-contract=off','-fno-fast-math','-O2',*extra,source,'-o','mutant']
for item in ['proof.cpp','tube.cpp']:
    for flag in ['-DNDEBUG','-ffast-math']:
        run(item+flag,compile(item,flag),1,'assertions required' if flag=='-DNDEBUG' else 'fast math forbidden')
oracle=(fresh/'tail/oracle.dat').read_text()
chart=(fresh/'finite/chart.txt').read_text()
assert oracle==(root/'oracle.dat').read_text() and chart==(root/'chart.txt').read_text()
t=[str(fresh/'tail/tube')]
(work/'chart.txt').write_text(chart)
run('nominal',t,0,marker,oracle)
abort=-signal.SIGABRT
key='s==std::to_string(v)'
for name,data in [('oracle',oracle),('chart',chart)]:
    rows=data.splitlines()
    offset=5 if name=='oracle' else 3
    badrow=rows[0].split();badrow[offset]='nan'
    for label,mut,reason in [
        ('missing',rows[1:],key),('duplicate',[rows[0]]+rows,key),
        ('wrong index',['9 '+rows[0].split(' ',1)[1]]+rows[1:],key),
        ('extra token',[rows[0]+' 0']+rows[1:],'stream.eof()&&!stream.bad()'),
        ('line split',[rows[0].replace(' ','\n',1)]+rows[1:],key),
        ('nan',[' '.join(badrow)]+rows[1:],'s.rfind("0x",0)'),
        ('blank',rows+[''],'f.peek()==EOF'),
        ('short',rows[:-1],'bool(std::getline(f,s))')]:
        bad='\n'.join(mut)+'\n'
        (work/'chart.txt').write_text(bad if name=='chart' else chart)
        run(name+':'+label,t,abort,reason,bad if name=='oracle' else oracle)
(work/'chart.txt').write_text(chart)
for value in ['0x0p0','-0x1p-28','0x1p-18']:
    o=oracle.splitlines();o[-1]=value+' '+' '.join(o[-1].split()[1:])
    run('radius '+value,t,abort,'rem[i]<cap[i]' if value=='0x1p-18' else 'rem[k]>0','\n'.join(o)+'\n')
code=(work/'tube.cpp').read_text()
for label,old,new,reason in [
    ('missing face','k:{-1,1}','k:{-1}','checked==4&&faceMask==3'),
    ('duplicate face','k:{-1,1}','k:{1,1}','checked==4&&faceMask==3'),
    ('energy','total.high() < -4.e-13','total.high() < -2.e-12','total.high() < -2.e-12'),
    ('slow edge','eJ.low()>2.7e-9','eJ.low()>3.0e-9','eJ.low()>3.0e-9'),
    ('normalization','Rh.high()<-.000029','Rh.high()<-.000031','Rh.high()<-.000031')]:
    (work/'mutant.cpp').write_text(once(code,old,new))
    run('build '+label,compile('mutant.cpp'),0,'')
    run('wrong '+label,['./mutant'],abort,reason,oracle)
py=(work/'bounds.py').read_text()
for name,old,new in [('discrete','end<f(3.5e-11)','end<f(1e-11)'),('motion','cost<f(4e-13)','cost<f(3e-13)'),('switch','init<rad**2','init<rad**2/2')]:
    changed=once(py,old,new)
    (work/'wrong.py').write_text(changed)
    run(name,[sys.executable,'-B','wrong.py'],1,next(x for x in changed.splitlines() if new in x and x.startswith('assert ')))
assert len(tests)==61 and len(set(tests))==61
print('PASS',len(tests),'checks, including 11 tests of the verdict function')
