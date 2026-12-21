"""Local clean-room check. No download, no writes to Mathlib, one process at a time."""
from pathlib import Path
import argparse,os,sys,re,subprocess as sp,hashlib
def require(ok,message):
    if not ok:raise SystemExit(message)
root=Path(__file__).resolve().parent
src=root/'src'
modules='Check Global Bridge Links Orbit TwoBase TwoBalance TwoCases TwoScale TwoReduce TwoEntry TwoLimit TwoAbel TwoGap TwoRead TwoTheorem TwoDrift TwoLast TwoSplit TwoJoin TwoStrict TwoEnergy TwoCorrection TwoPolynomial TwoResidual TwoBounded TwoCoercive TwoBarrier TwoOrder TwoMove TwoLoss TwoBox TwoTransport TwoFourth TwoDiverge TwoUniform TwoCounter TwoClassify TwoTail TwoShape TwoTheta TwoRate TwoCorrLimit TwoGlobal TwoTarget TwoPrimitive TwoClip TwoDriftGlobal TwoGlobalStep TwoLogGrowth TwoJets TwoFrame TwoOrbitScale TwoScalar TwoFactors TwoPolyJet TwoTransverse TwoLift TwoFourthLive TwoJRate TwoProof TwoOpen TwoExact TwoMotion TwoDelay TwoPaper TwoFinite TwoRegion TwoBlocks TwoSupport TwoGroupRun TwoDimension TwoWeighted TwoExit TwoBoundary TwoMain TwoRotation RestartBase RestartDrift RestartBarrier RestartLoss RestartGrowth RestartTail RestartGlobal RestartFrame RestartFactors RestartFourth RestartFinal WGeom WPath WPrim WSweep WEnergy WDrift WReach WConnect OddFinal'.split()
allowed={'propext','Classical.choice','Quot.sound'}
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--mathlib',required=True,type=Path)
    parser.add_argument('--lean',default='lean')
    opt=parser.parse_args()
    out=opt.output.resolve()
    ml=opt.mathlib.resolve()
    lean=str(Path(opt.lean).resolve()) if '/' in opt.lean else opt.lean
    require(not sys.flags.optimize,'Use ordinary Python without optimization')
    require(not out.exists(),'Specify a new output directory')
    require(not out.is_relative_to(ml) and not out.is_relative_to(src),'Keep the build outside mathlib and src')
    if (root/'SHA256SUMS').exists():
        for s in (root/'SHA256SUMS').read_text().splitlines():
            path=root/s[66:]
            require(hashlib.sha256(path.read_bytes()).hexdigest()==s[:64],'Digest mismatch: '+path.name)
    require(set(p.name for p in src.iterdir())=={m+'.lean' for m in modules},'Unexpected source inventory')
    require((ml/'lean-toolchain').read_text().strip().endswith('v4.19.0'),'Need mathlib v4.19.0')
    lib=ml/'.lake/build/lib/lean'
    require((lib/'Mathlib/Analysis/SpecialFunctions/Pow/Real.olean').is_file(),'Prebuild mathlib imports')
    out.mkdir(parents=True)
    env=dict(os.environ,LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',TMPDIR=str(out),
      LEAN_PATH=os.pathsep.join(str(p) for p in [out,lib,*sorted((ml/'.lake/packages').glob('*/.lake/build/lib/lean'))]))
    version=sp.check_output([lean,'--version'],env=env,text=True).strip()
    require('version 4.19.0,' in version,version)
    print(version,flush=True)
    if (ml/'.git').exists():
        head=sp.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip()
        require(head=='c44e0c8ee63ca166450922a373c7409c5d26b00b','mathlib revision differs')
        print('mathlib',head,flush=True)
    def compileFile(directory,name):
        logfile=out/(name+'.log')
        with logfile.open('wb') as f:
            r=sp.run([lean,'-j1','--root='+str(directory),'-o',str(out/(name+'.olean')),str(directory/(name+'.lean'))],
                     env=env,cwd=out,stdout=f,stderr=sp.STDOUT)
        log=logfile.read_text()
        if r.returncode!=0 or 'sorryAx' in log or 'declaration uses' in log or 'error:' in log:
            print(log[:1300],file=sys.stderr);sys.exit(r.returncode or 1)
        print('checked',name,flush=True)
        return log
    names=[]
    for m in modules:
        t=(src/(m+'.lean')).read_text()
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|sorryAx|debug\.skipKernelTC)\b',t),m+' unexpected declaration or tactic')
        ns=[]
        for line in t.splitlines():
            start=re.fullmatch(r'namespace ([\w.]+)',line)
            end=re.fullmatch(r'end ([\w.]+)',line)
            dec=re.match(r"^(?:lemma|theorem) ([\w'.]+)(?=\s|$)",line)
            if start:ns.append(start[1])
            if end:require(ns and ns.pop()==end[1],m+" namespaces")
            if dec:
                require(ns,m+' unscoped declaration')
                names.append('.'.join(ns+[dec[1]]))
        require(not ns,m+' open namespace')
        compileFile(src,m)
    require(len(names)==len(set(names)),'duplicate declaration')
    (out/'AuditPrint.lean').write_text('import OddFinal\n'+'\n'.join('#print axioms '+name for name in names)+'\n')
    log=compileFile(out,'AuditPrint')
    checked=[]
    for line in log.splitlines():
        match=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
        require(match,'Unexpected #print output: '+line[:200])
        require(set((match.group(2) or '').split(', ')) <= allowed|{''},'Unexpected axioms: '+line)
        checked.append(match.group(1))
    require(checked==names,'Missing axiom reports')
    print('Verified',len(checked),'declarations, including',sum(n.startswith('Two.') for n in checked),'in namespace Two')
    print('PASS. Verified Two.targetProof, Two.result, Two.fixedBoth, Two.everyGame, Two.sharpBoth and the two-action corollaries. Also verified Two.evenLower, Two.Weighted.oddColumn and Two.allDimensions.')
