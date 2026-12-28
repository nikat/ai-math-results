"""Re-use the emitted program from add23.bin with different data words."""
from tag import ID,read_frame
from engine import add_input,layout,val,stacks
from pathlib import Path
import subprocess,tempfile
from hashlib import sha256
def pieces(word):
    parts=[]
    start=2
    # Program and memory form consecutive paired runs.
    for j in range(4,len(word),2):
        if (word[j] in (9,22))!=(word[j-2] in (9,22)):
            parts.append(word[start:j]);start=j
    parts.append(word[start:])
    assert len(parts)==23
    return parts
def main():
    source=Path('cases/add23.bin').read_bytes()
    p=pieces(source)
    assert tuple(ID[c] for c in ['lA0','lA1'])==(9,22)
    print('unchanged program bytes',sum(map(len,p[::2])),'SHA256',sha256(b''.join(p[::2])).hexdigest(),flush=True)
    with tempfile.TemporaryDirectory(dir='cases') as folder:
        for a,b in [(0,0),(1,1),(3,3),(7,8)]:
            new=p.copy()
            for i,v in enumerate(layout(add_input(a,b),[])):
                new[2*i+1]=bytes(t for bit in v for t in (9+13*bit,0))
            z=source[:2]+b''.join(new)
            name=Path(folder)/'trial'
            name.with_suffix('.bin').write_bytes(z)
            subprocess.run(['./sweep','--raw',str(name)],check=True,stdout=subprocess.PIPE)
            left,right=stacks(read_frame(name.with_suffix('.frame').read_bytes()))
            assert val(left)==a+b and not right
            print('add',a,b,'input',len(z),'result',val(left),flush=True)
if __name__=='__main__':main()
