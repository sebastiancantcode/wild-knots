"""Measure source files imported by a Lean module or ranges reported by Reach.lean.
Usage: python3 scripts/measure.py Product.Components verification/counts/product.tsv
Run from the root of the relevant project. No dependencies outside Python 3.
"""
import re
import sys
from pathlib import Path

def path(name):
    return Path(name.replace('.', '/') + '.lean')

def imports(root):
    seen = {}
    def visit(name):
        if name in seen:
            return
        src = path(name).read_text(encoding='utf8')
        seen[name] = len(src.splitlines())
        for mod in re.findall(r'^(?:public )?import ((?:WildKnot|Simple|Product)\.[\w.]+)', src, flags=re.M):
            visit(mod)
    visit(root)
    return seen

def covered(filename):
    result = set()
    modules = set()
    for row in Path(filename).read_text(encoding='utf8').splitlines():
        name, decl, first, last = row.split('\t')
        modules.add(name)
        if int(first):
            result.update((name, line) for line in range(int(first), int(last) + 1))
    return modules, result

def compare(root,filename):
    files=imports(root)
    mods, lines=covered(filename)
    print(root, 'imports',len(files),'project files containing',sum(files.values()),'lines.')
    print('Reached',len(mods),'project modules covering',len(lines),'lines.')
    assert mods.issubset(files), mods.difference(files)
    assert all(1 <= i <= files[m] for m,i in lines)
    for lib in ['WildKnot.', 'Simple.', 'Product.']:
        ns = [m for m in files if m.startswith(lib)]
        if ns:
            print(lib[:-1],len(ns),'files,',sum(files[m] for m in ns),'physical lines,',
                  sum(1 for m,i in lines if m.startswith(lib)),'covered lines.')
if __name__ == '__main__':
    compare(sys.argv[1],sys.argv[2])
