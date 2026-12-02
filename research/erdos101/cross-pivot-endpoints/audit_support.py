"""Replay the research declarations without registering them as project targets."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

FC_PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
CHECKER_PIN = '57db9ac85b6fde6a862ebe2989c6d8664dd6571d'
CHECKER_DIGESTS = {
    'tools/check.sh':'566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6',
    'tools/lint.py':'f662e67961ca158b16f54db770677883331650ee17f1b43dd5d6af1187cc5d34',
    'tools/oma_audit.lean':'a02f308e18dd140361e4a3f32d2f115dea2b9bcc8d699811cf9dcb8da32b506c',
    'data/catalog.json':'ecb4877fc0a9c2e52f39d7cc76260a4a6370ce9fb2335839422d1422086a357f'}
ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext','Classical.choice','Quot.sound'}

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def run(args,cwd,env=None):
    p=sp.run(args,cwd=cwd,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout.strip()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay-only',action='store_true',
                        help='verify the two upstream inputs actually used by the kernel replay')
    parser.add_argument('fc',type=Path)
    parser.add_argument('checker',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('modules',nargs='+')
    opts=parser.parse_args()
    fc,checker=opts.fc.resolve(),opts.checker.resolve()
    assert run(['git','rev-parse','HEAD'],fc)==FC_PIN
    required=('tools/oma_audit.lean','data/catalog.json') if opts.replay_only else CHECKER_DIGESTS
    assert all(digest(checker/name)==CHECKER_DIGESTS[name] for name in required)
    assert json.loads((checker/'data/catalog.json').read_text())['meta']['upstreamCommit']==FC_PIN
    leanpath=run(['lake','env','printenv','LEAN_PATH'],fc)
    paths=[str((fc/entry).resolve()) for entry in leanpath.split(os.pathsep) if entry]
    lean=run(['lake','env','which','lean'],fc)
    replay=str(Path(lean).with_name('leanchecker'))
    receipt={'formal_conjectures':FC_PIN,'checker':CHECKER_PIN,'lean':run([lean,'--version'],fc),'modules':{}}
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp]+paths),
                 ELAN_TOOLCHAIN=(fc/'lean-toolchain').read_text().strip(),
                 PATH=str(Path(lean).resolve().parent)+os.pathsep+os.environ['PATH'])
        for mod in opts.modules:
            source=ROOT/(mod+'.lean')
            decls=re.findall(r'^theorem (\w+)',source.read_text(),re.M)
            namespace,=re.findall(r'^namespace (\w+)',source.read_text(),re.M)
            names=[namespace+'.'+d for d in decls]
            (work/source.name).write_bytes(source.read_bytes())
            run([lean,'-o',mod+'.olean',source.name],work,env)
            run([replay,mod],work,env)
            driver=work/'Audit.lean'
            driver.write_text('import '+mod+'\n'+(checker/'tools/oma_audit.lean').read_text()+
                              '\n'+'\n'.join('#oma_axioms '+name+' skipping' for name in names)+'\n')
            logs=run([lean,driver.name],work,env)
            records={}
            for name in names:
                match=re.search(re.escape("'"+name+"' depends on axioms: [")+r'([^\]]*)\]',logs)
                if match:
                    axioms=match[1].split(', ')
                else:
                    assert "'"+name+"' does not depend on any axioms" in logs,logs
                    axioms=[]
                assert set(axioms)<=ALLOWED
                records[name]={'axioms':axioms,'registered_slot':None}
            receipt['modules'][mod]={'sha256':digest(source),'kernel_replay':'pass','declarations':records}
            print(mod,len(names),'declarations passed',flush=True)
    opts.output.write_text(json.dumps(receipt,indent=2)+'\n')

if __name__=='__main__':
    main()
