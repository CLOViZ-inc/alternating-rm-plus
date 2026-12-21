"""Confirm the exact theorem type and reject changes to the average, game and check inputs."""
import argparse, hashlib, os, sys, re, shutil, subprocess as sp, tempfile
from pathlib import Path
def need(b,message):
    if not b:raise SystemExit(message)
if __name__ != '__main__':raise SystemExit('Use as a script')
p=argparse.ArgumentParser()
p.add_argument('build',type=Path)
p.add_argument('--lean',default='lean')
p.add_argument('--mathlib',type=Path,required=True)
a=p.parse_args()
need(not sys.flags.optimize,'Ordinary Python required')
root=Path(__file__).resolve().parent
out=a.build.resolve()
ml=a.mathlib.resolve()
lean=str(Path(a.lean).resolve()) if '/' in a.lean else a.lean
need((out/'OddFinal.olean').is_file(),'Complete build.py first')
need(out.parent!=ml and not out.parent.is_relative_to(ml),'Choose a build outside mathlib')
if (root/'SHA256SUMS').exists():
    for s in (root/'SHA256SUMS').read_text().splitlines():
        need(hashlib.sha256((root/s[66:]).read_bytes()).hexdigest()==s[:64],'Input mismatch: '+s[66:])
with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
    d=Path(tmp)
    env=dict(os.environ,LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',TMPDIR=str(d),PYTHONDONTWRITEBYTECODE='1',
        LEAN_PATH=os.pathsep.join(str(x) for x in [out,ml/'.lake/build/lib/lean',
          *sorted((ml/'.lake/packages').glob('*/.lake/build/lib/lean'))]))
    def call(cmd):
        return sp.run(cmd,cwd=d,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    code="""import OddFinal
open Finset
theorem verify (C : ℝ) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ C < (n:ℝ) * Orbit.gap
      (fun i j : Bool => (if i then (if j then 9 else -3) else (if j then -3 else 1))/16)
      (fun _ => 1) n := Two.explicitMatrix C m
#print axioms verify
"""
    def check(s):
        (d/'Probe.lean').write_text(s)
        return call([lean,'-j1','--root='+str(d),'Probe.lean'])
    run=check(code)
    need(run.returncode==0 and not re.search('warning:|error:|sorryAx',run.stdout) and
       "depends on axioms: [propext, Classical.choice, Quot.sound]" in run.stdout,run.stdout[:400])
    print('PASS: direct Orbit.gap, constant weights, fixed matrix, no analytic input')
    for mode,s in [('linear weight',code.replace('(fun _ => 1)','(fun t => (t:ℝ)+1)')),
        ('changed matrix',code.replace('then 9','then 8'))]:
        run=check(s)
        need(run.returncode!=0 and 'type mismatch' in run.stdout and 'Two.explicitMatrix' in run.stdout and
             'error: unknown module' not in run.stdout,run.stdout[:600])
        print('REJECTED: '+mode+' (type mismatch)')
    rates="""import OddFinal
open Filter Topology
theorem allGames (A : Bool → Bool → ℝ) (l : Bool) :
    Tendsto (fun n : ℕ => (n:ℝ)^((5:ℝ)/7) * Orbit.gap A
      (fun t => if l then (t:ℝ)+1 else 1) n) atTop (𝓝 0) := Two.everyGame A l
theorem sameGame : ∀ ε : ℝ, 0 < ε →
    ∃ M : Bool → Bool → ℚ, ∀ l : Bool,
      Tendsto (fun n : ℕ => (n:ℝ)^(5/7+ε)*Orbit.gap (fun i j => (M i j : ℝ))
        (fun t => if l then (t:ℝ)+1 else 1) n) atTop atTop := Two.sharpBoth
noncomputable def fixed : Bool → Bool → ℝ :=
  fun i j => (if i then (if j then 9 else -3) else (if j then -3 else 1))/16
theorem constants : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)/4)*Orbit.gap fixed (fun _ => 1) n) atTop (𝓝 C) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)/4)*Orbit.gap fixed (fun t => (t:ℝ)+1) n)
      atTop (𝓝 (2/5*C)) := by
  have e : fixed = Two.counter := by
    funext i j;cases i <;> cases j <;> norm_num [fixed,Two.counter,Two.normal,Two.index]
  rw [e];exact Two.fixedBoth.1
theorem normalCase (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hne : a ≠ 1/2 ∨ b ≠ 1/2)
    (hn : ∃ t, 0 < Two.R (Two.normal a b) t ∧ 0 < Two.S (Two.normal a b) t ∧
      Real.sqrt ((a^2+(1-a)^2)^3) * Real.sqrt ((b^2+(1-b)^2)^3) <
        3*Two.R (Two.normal a b) t*Two.S (Two.normal a b) t) :
    let d := (1:ℝ)/(7/2+4*(a-1/2)^2+4*(b-1/2)^2)
    ∃ C : ℝ, 0 < C ∧ ∀ l : Bool, Tendsto
      (fun n : ℕ => (n:ℝ)^(1-d)*Orbit.gap (Two.normal a b)
        (fun t => if l then (t:ℝ)+1 else 1) n)
      atTop (𝓝 ((if l then 2*d/(1+d) else 1)*C)) :=
  Two.result.1 _ _ ⟨ha,ha',hb,hb',hne⟩ hn
#print axioms allGames
#print axioms sameGame
#print axioms constants
#print axioms normalCase
"""
    run=check(rates)
    need(run.returncode==0 and not re.search('warning:|error:|sorryAx',run.stdout) and
       all("'"+nm+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in run.stdout
       for nm in ('allGames','sameGame','constants','normalCase')),run.stdout[:1050])
    print('PASS: all real 2 x 2 games, exponent 5/7, both explicit weights')
    print('PASS: one rational game per epsilon for both weights, divergence to infinity')
    print('PASS: explicit matrix, exponent 3/4, common C > 0 and exact ratio 2/5')
    print('PASS: explicit normal hypotheses, exponents and factors, no additional analytic hypotheses')
    for label,old,new,proof in [('exponent','(5:ℝ)/7','(6:ℝ)/7','Two.everyGame'),
                                ('linear constant','2/5*C','3/5*C','Two.fixedBoth')]:
        run=check(rates.replace(old,new))
        need(run.returncode!=0 and 'type mismatch' in run.stdout and proof in run.stdout
              and 'unknown module' not in run.stdout,run.stdout[:700])
        print('REJECTED: changed '+label+' (type mismatch)')
    extra="""import OddFinal
open Filter Topology Finset
theorem checkEven (m : ℕ) (h : 0 < m) (e : ℝ) (he : 0 < e) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype.card I = 2*m)
        (A : I → I → ℚ), Two.FullUnique (fun i j => (A i j:ℝ)) ∧ ∀ l : Bool,
      Tendsto (fun n : ℕ => (n:ℝ)^(5/7+e)*Orbit.gap (fun i j => (A i j:ℝ))
        (fun t => if l then (t:ℝ)+1 else 1) n) atTop atTop := Two.evenLower m h e he
theorem checkRegion : IsOpen Two.region ∧ Two.region.Nonempty :=
  ⟨Two.regionOpen,Two.regionNonempty⟩
theorem checkDegenerate (A : Two.Game) (h : ¬ Two.Interior A) :
    (∀ᶠ n in atTop, Two.lastGap A n = 0) ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, 0 ≤ Orbit.gap A (fun t => (t:ℝ)+1) n ∧
      (n:ℝ)^(2:ℝ)*Orbit.gap A (fun t => (t:ℝ)+1) n ≤ C :=
  ⟨Two.stableGap A h,Two.fasterLinear A h⟩
theorem checkCfr :
    ∃ C : ℝ, 0 < C ∧ ∀ (l sx sy : Bool) (k : ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)/4)*Two.blindGap Two.counter l sx sy k n)
        atTop (𝓝 ((if l then (2:ℝ)/5 else 1)*C)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)*Two.blindGap Two.counter l sx sy k n) atTop atTop := by
  obtain ⟨C,hc,p⟩ := Two.cfrCounter
  refine ⟨C,hc,fun l sx sy k => ?_⟩
  rw [show (if l then (2:ℝ)/5 else 1) = Two.factor l (1/4) by cases l <;> norm_num [Two.factor]]
  exact p l sx sy k
#print axioms checkEven
#print axioms checkRegion
#print axioms checkDegenerate
#print axioms checkCfr
"""
    run=check(extra)
    need(run.returncode==0 and not re.search('warning:|error:|sorryAx',run.stdout) and
       all("'"+nm+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in run.stdout
       for nm in ('checkEven','checkRegion','checkDegenerate','checkCfr')),run.stdout[:1050])
    print('PASS: cardinality 2m, rational payoffs, unique fully mixed equilibrium, one game for both weights')
    print('PASS: checkRegion verifies openness and nonemptiness of Two.region')
    print('PASS: checkDegenerate verifies eventual zero last gap and a linear-average O(T^-2) bound when Two.Interior fails')
    print('PASS: blind CFR+, row and column shifts, arbitrary fixed delay and explicit coefficient')
    run=check(extra.replace(' = 2*m)',' = 2*m+1)'))
    need(run.returncode!=0 and 'type mismatch' in run.stdout and 'Two.evenLower' in run.stdout
         and 'unknown module' not in run.stdout,run.stdout[:700])
    print('REJECTED: using even-dimensional proof for odd cardinality (type mismatch)')
    declared=(root/'Statements.lean').read_text()
    run=check(declared)
    need(run.returncode==0 and not re.search('warning:|error:|sorryAx',run.stdout) and
       all("'"+nm+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in run.stdout
       for nm in ('checkDimensions','checkSingle','checkThree','checkColumn')),run.stdout[:1250])
    print('PASS: theorem 4, cardinality n >= 3, fully mixed unique saddle and both weights on a single rational matrix')
    print('PASS: checkSingle verifies existence for n >= 2 with both explicit weights on one matrix; its type does not specify the block construction')
    print('PASS: specialization to dimension three')
    print('PASS: column convergence and positive coefficient with multiplicity m, no entrance or convergence hypothesis')
    for label,old,new,proof in [
        ('cardinality in theorem 4','Fintype.card I = n)','Fintype.card I = n+1)','Two.allDimensions'),
        ('exponent in theorem 4','^(5/7+ε)','^(1/2+ε)','Two.allDimensions'),
        ('column multiplicity','+ m * Qm','+ (m+1) * Qm','oddColumn')]:
        need(declared.count(old)>0,'Control did not modify statement')
        run=check(declared.split('#print axioms',1)[0].replace(old,new,1))
        need(run.returncode!=0 and 'type mismatch' in run.stdout and proof in run.stdout and
           'unknown module' not in run.stdout and 'sorryAx' not in run.stdout,run.stdout[:1100])
        print('REJECTED: changed '+label+' (type mismatch)')
    stage=d/'stage'
    stage.mkdir()
    shutil.copyfile(root/'build.py',stage/'build.py')
    shutil.copytree(root/'src',stage/'src')
    def digest():
        files=sorted((stage/'src').glob('*.lean'))
        (stage/'SHA256SUMS').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  src/'+f.name+'\n' for f in files))
    digest()
    def reject(why,options=()):
        run=call([sys.executable,'-B',*options,str(stage/'build.py'),'--lean',lean,'--mathlib',str(ml),str(d/'bad')])
        need(run.returncode!=0 and run.stdout.strip().splitlines()[-1:]==[why] and "Traceback" not in run.stdout and "error:" not in run.stdout and 'PASS' not in run.stdout,run.stdout[:300])
        print('REJECTED: '+why)
    reject('Use ordinary Python without optimization',['-O'])
    first=stage/'src/Check.lean'
    first.write_text(first.read_text()+'\ntheorem injected : False := by sorry\n')
    reject('Digest mismatch: Check.lean')
    digest()
    reject('Check unexpected declaration or tactic')
    print('PASS: 13 exact type checks and 11 negative controls')
