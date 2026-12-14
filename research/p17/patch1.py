
s=open('relocate.py').read()
a="    if f.endswith('.npy') and '/' not in f and not f.startswith('b_') and not f.startswith('tan') and not f.startswith('reg'):"
assert a in s
s=s.replace(a,"    import os\n    if not os.path.exists(f):")
open('relocate.py','w').write(s)
