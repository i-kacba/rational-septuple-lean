# Fully qualified (non-private) declaration names per file; report names declared in more than one file.
import re, sys, glob, collections
files=sorted(glob.glob('lean/Septuple/*.lean')+glob.glob('lean/Disproof/*.lean')+glob.glob('refl/*.lean')+glob.glob('honest/*.lean'))
DECL=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(private|protected)\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:({\[]+)')
owner=collections.defaultdict(list)
mods={}
for f in files:
    src=open(f,encoding='utf-8').read()
    src=re.sub(r'/-.*?-/','',src,flags=re.S)
    stack=[]
    for line in src.split('\n'):
        m=re.match(r'^namespace\s+(\S+)',line)
        if m: stack.append(('ns',m.group(1))); continue
        m=re.match(r'^section\b\s*(\S*)',line)
        if m: stack.append(('sec',m.group(1))); continue
        m=re.match(r'^end\b\s*(\S*)',line)
        if m and stack: stack.pop(); continue
        m=DECL.match(line)
        if m:
            vis,kind,name=m.groups()
            if vis=='private' or kind=='instance' and name.startswith('['): continue
            ns='.'.join(x for k,x in stack if k=='ns')
            fq=name[len('_root_.'):] if name.startswith('_root_.') else (ns+'.'+name if ns else name)
            owner[fq].append(f)
dups={k:v for k,v in owner.items() if len(set(v))>1}
byfiles=collections.Counter(tuple(sorted(set(v))) for v in dups.values())
print('files',len(files),'decls',len(owner),'duplicated names',len(dups))
for fs,c in byfiles.most_common(60): print(c, ' & '.join(x.split('/')[-1] for x in fs))
