"""A negative control must reach the intended check without a success marker."""
if not __debug__:
    raise SystemExit("optimization disables checks")
import re,signal
SUCCESS=re.compile(r'\bPASS\b|\bverified\s+(?:4\s+sides|prefix)\b|\bchecked(?:\s+scalar inequalities)?\s*$|\bvalidated guards\b|POINT TEST ONLY',re.M|re.I)
class Misclassification(RuntimeError):
    pass

def outcome(r,expected,reason):
    if expected==0:
        if r.returncode or reason not in r.stdout:
            raise Misclassification(('positive',r.returncode,reason,r.stderr[-350:]))
        return
    for kind,stream in [('stdout',r.stdout),('stderr',r.stderr)]:
        if SUCCESS.search(stream):
            raise Misclassification(('success marker',kind))
    if r.returncode!=expected:
        raise Misclassification(('status',r.returncode,expected,r.stderr[-300:]))
    err=r.stderr.strip()
    if not reason or reason not in err:
        raise Misclassification(('cause',reason,err[-500:]))
    if expected==-signal.SIGABRT:
        if not any('assert' in line.lower() and reason in line for line in err.splitlines()):
            raise Misclassification(('assertion',reason,err[-300:]))
    elif reason.startswith('assert '):
        if not err.endswith('AssertionError') or reason not in [s.strip() for s in err.splitlines()]:
            raise Misclassification(('traceback',reason,err[-400:]))
    elif reason.startswith('optimization ') or reason.startswith('proof checks '):
        if err!=reason:
            raise Misclassification(('optimization guard',err))
    elif reason in ('fast math forbidden','assertions required'):
        if not any('error:' in line and reason in line for line in err.splitlines()):
            raise Misclassification(('compilation',err[-500:]))
