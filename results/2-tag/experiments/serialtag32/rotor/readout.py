from pathlib import Path
from tag import read_frame
from model import stacks,val,slots
def show():
    for name,expected in [('expand',([],[])),('both',([],[])),('add23',([1,0,1],[]))]:
        f=Path('cases/'+name+'.frame').read_bytes()
        z=read_frame(f)
        a,b=stacks(z)
        assert (a,b)==expected and not any(z[1::2])
        print(name,'slots',slots(z),'stacks',a,b,'value',val(a))
if __name__=='__main__':show()
