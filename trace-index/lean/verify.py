"""Rebuild in a fresh directory. No local .olean is used as an input."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
core = "TraceIndex Dichotomy Apery Minus Peaks RowsAB RowsCD Classification Powers Main Runs ReverseAB ReverseCD Generation Families Unique Stable Moving Fixed PowerLaw Windows Intervals Residues Radical Arithmetic Boundary EdgePowers EdgeCount Equality Fiber NormalForms StrictBound Filtration Depth TraceBasis Counting Saturation TraceLaw MiddleTrace Realize TypeThree Pairs Layers FiberLaw FiberShift ConeShape ConeRules Sharp Examples Figure Extremal Certificates".split()
series = "Series Maps Iso Rank RingClassification Consequences Support Intermediate Normalization EquationEight Coordinates ExactSequence Kernels Cokernel ConePolynomial Presentation Rees GradedMap FiberRing RegularX Reduction Socle ConeCriteria Rescaled Removing Manuscript".split()
parser = argparse.ArgumentParser()
parser.add_argument('--core', action='store_true', help='Standard library only, Lean 4.19')
parser.add_argument('--packages',type=Path,default=root/'.lake/packages')
parser.add_argument('--log',type=Path)
parser.add_argument('--single', action='store_true', help='Combine the standard library sources before compilation')
args = parser.parse_args()
version = '4.19.0' if args.core else '4.13.0-rc3'
lean = ['lean','+leanprover/lean4:v'+version]
modules = core if args.core else core+series
allowed = {'propext','Quot.sound','Classical.choice'}

def run(cmd,cwd,env=None):
    proc = subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,encoding='utf8')
    if proc.returncode:
        sys.exit(proc.stdout+proc.stderr)
    return proc.stdout.strip()

def checks(src):
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx)\b',src):
        sys.exit('Unexpected proof escape')
    stack, result = [], []
    for line in src.splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        if line.startswith('end '):
            if stack.pop() != line.split()[1]:
                sys.exit('Unexpected namespace')
        m = re.match(r'^(?:private )?theorem ([\w.\']+)',line)
        if m:
            result.append('.'.join(stack+[m.group(1)]))
    if stack or not result:
        sys.exit('No audit entries or unclosed namespace')
    return result

libs = []
if not args.core:
    for pkg in json.loads((root/'lake-manifest.json').read_text('utf8'))['packages']:
        dep = args.packages.resolve()/pkg['name']
        if not dep.is_dir():
            sys.exit('Missing dependency '+dep.name+'. See README.md for Lake setup.')
        rev = run(['git','rev-parse','HEAD'],dep)
        if rev != pkg['rev']:
            sys.exit('Revision mismatch: '+dep.name)
        libs.append(str(dep/'.lake/build/lib'))

report=[run(lean+['--version'],root)]
total=0
with tempfile.TemporaryDirectory(prefix='trace-audit-') as folder:
    tmp=Path(folder)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([folder]+libs))
    if args.single:
        jobs = ['ExponentProofs']+([] if args.core else series)
    else:
        jobs = modules
    for mod in jobs:
        if mod=='ExponentProofs':
            lines=['import Std']
            for unit in core:
                lines.append('-- '+unit+'.lean')
                lines.extend(line for line in (root/(unit+'.lean')).read_text('utf8').splitlines()
                             if not line.startswith('import '))
            src='\n'.join(lines)
        else:
            src=(root/(mod+'.lean')).read_text('utf8')
            if args.single:
                imports=re.findall(r'^import (\w+)$',src,re.M)
                for imp in imports:
                    if imp in core:
                        src=src.replace('import '+imp+'\n','import ExponentProofs\n')
        names=checks(src)
        suffix='\n'.join('#print axioms '+name for name in names)
        (tmp/(mod+'.lean')).write_text(src+'\n'+suffix+'\n',encoding='utf8')
        opts=['-t0','-j2','-DwarningAsError=true']
        if not args.core and (mod in core or mod=='ExponentProofs'):
            opts.append('-Dlinter.unusedVariables=false')
        out=run(lean+opts+['-o',mod+'.olean',mod+'.lean'],tmp,env)
        rows=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
        got=[re.sub(r'^_private\.[^.]+\.\d+\.','',name) for name,deps in rows]
        if got != names:
            sys.exit('Mismatched audit entries: '+mod+'\n'+out)
        for name,deps in rows:
            used={d.strip() for d in deps.split(',') if d.strip()}
            if used-allowed:
                sys.exit(name+' uses '+str(used-allowed))
        total+=len(names)
        report+=['\n'+mod+'.lean',out]
        print('OK',mod,len(names),flush=True)

result=f'PASS: {total} theorems across {len(modules)} modules.'
print(result)
if args.log:
    args.log.write_bytes(('\n'.join(report+[result])+'\n').encode('utf8'))
