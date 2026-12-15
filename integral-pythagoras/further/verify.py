"""Finite inequalities in Further restrictions at two."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
primary = ('quarter_trace','quartic_place','quartic_split','quartic_obstruction',
           'energy_certificate','translated_certificate')
independent = ('quartic_place','quartic_split','quartic_obstruction','energy','translated')

if __name__ == '__main__':
    if sys.version_info < (3,9) or not __debug__:
        sys.exit('Use Python 3.9+ with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--suite',choices=('primary','independent','both'),default='primary')
    mode=parser.parse_args().suite
    files=[]
    if mode!='independent':
        files.extend('computations/'+name+'.py' for name in primary)
    if mode!='primary':
        files.extend('verification/'+name+'_crosscheck.py' for name in independent)
    for filename in files:
        print('\n'+filename,flush=True)
        subprocess.run([sys.executable,'-B',filename],cwd=root,check=True)
    print('\nAll requested checks passed.')
