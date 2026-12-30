"""Run with the Lean and Mathlib versions in the README. No downloads."""
from pathlib import Path
import hashlib, os, re, subprocess as sp, sys, tempfile
if not __debug__: raise RuntimeError("Run without -O")
base=Path(__file__).resolve().parent
modules="KernelEquality JointSupport HMResidual HMBridge HMStrict HMJoint HMMixture HMRepresented HMStandard HMMaximal HMQuadratic HMCongruence HMComparison HMRestriction HMConnect HMTheorem HMFatou HMMaxLimit HMPetzLimit HMRegular HMHalfLine HMFrom22 HMFourPoint HMEntropy".split()
def read(p):return p.read_text(encoding="utf-8-sig")
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for row in read(base/'SHA256SUMS.txt').splitlines():
    h,n=row.split('  ',1)
    assert digest(base/n)==h,n
if '--hashes' in sys.argv:
    print('All prefixed source and audit digests match.')
    sys.exit(0)
with tempfile.TemporaryDirectory() as work:
    private=Path(work)
    env=dict(os.environ,LEAN_NUM_THREADS="1")
    env['LEAN_PATH']=str(private)+os.pathsep+env.get('LEAN_PATH','')
    def run(*cmd):
        p=sp.run(cmd,cwd=base,capture_output=True,env=env)
        msg=(p.stdout+p.stderr).decode('utf8','replace')
        if p.returncode or re.search('error[:(]|warning:|sorryAx|panic|unknown declaration',msg,re.I):
            raise RuntimeError((cmd,msg[-1400:]))
        return msg
    assert 'version 4.37.1' in run('lean','--version')
    opts=['lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-Dwarn.sorry=true','-DmaxHeartbeats=450000']
    for name in modules:
        raw=base/(name+'.lean')
        run(*opts,'-o',str(private/(name+'.olean')),raw.name)
        print('built',name,digest(raw),flush=True)
    names=re.findall(r'(?m)^#print axioms (\S+)',read(base/'Audit.lean'))
    assert names and len(names)==len(set(names))
    reply=run(*opts,'Audit.lean')
    records=re.findall(r"(?m)^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",reply)
    assert sorted(x[0] for x in records)==sorted(names)
    for n,s in records:
        assert set(re.findall(r"[\w.]+",s))<={'propext','Quot.sound','Classical.choice'},(n,s)
    print(reply,flush=True)
    replay=run('leanchecker','--verbose',*modules)
    printed=set(re.findall(r'(?m)^replaying (\w+)\s*$',replay))
    assert set(modules)<=printed,printed
    print(replay)
    print(len(modules),'modules and',len(names),'axiom reports passed')
