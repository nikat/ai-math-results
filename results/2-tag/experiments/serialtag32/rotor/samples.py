from build import *
from stripes import stripe_pack as pack
from compact import compact
from pathlib import Path
from struct import pack as binary
def source(hw,a,b):
    ms,t=literal_program(hw.program)
    y,ds,starts=pack(ms,t)
    blocks=hw.initial(a,b)
    return y,ds,blocks,ms,t,starts
def seed(path,P,a,b):
    hw=compact(P)
    y,ds,blocks,ms,t,starts=source(hw,a,b)
    print(path,'input',2*(1+len(y)+sum(map(len,blocks))),'K',len(y),'ones',sum(y),'H',hw.n,'commands',len(ms),'test',starts[t])
    with open(path+'.seed','wb') as f:
        # A lossless description of the initial queue. Program Y, tap
        # distances and physical words; no command list or transition code.
        f.write(binary('<I11I',len(y),*ds))
        for v in blocks:
            f.write(binary('<I',len(v)))
            f.write(bytes(v))
        f.write(y)
    with open(path+'.check','wb') as f:
        for u,m in zip(starts,ms):f.write(binary('<IH',u,m))
