"""Each hex digit is a selection on the four final blocks.
Low three bits select the three short registers. A zero high bit selects the last 1.
The first digit of an instruction also selects the controller ring.
"""
from array import array
from engine import FRONT
# Truth table bits indexed by 2*accumulator+input. Preserve or clear input.
KEEP='01256f 007c3565d 07c3565d 0130d50b 02475d 0076025670 0305c5c 02077055d 0d065d 00305c5c 076025670 027c20d5c 010e 0077605c 077605c 012b55d'.split()
DROP='765d 11206055d 106c3565d 756c5e 3465d 15c25667f 102575d 137c20d5c 13475d 1356019 14c256670 12067055d 365d 135476f 102576e 76f5c'.split()
WRITE1='3eb' # T(a) to U(a), writes a to a blank
WRITE2='65d' # U(a) to T(0), writes a to a blank
SIZE='7d'
PASS=KEEP[12]
def tail_mask(code):
    return (int(code,16)^8)<<7
def masks(pattern,extra=0,control=True):
    return array('H',[tail_mask(c)|((64*control)|extra if i==0 else 0) for i,c in enumerate(pattern)])
def literal_program(plan):
    data=array('H')
    test=None
    skip=masks(PASS)
    for op,arg in plan:
        if op=='skip':data.extend(skip*arg)
        elif op=='blank':data.extend(masks('0')*arg)
        elif op=='test':
            test=len(data)
            data.extend(masks('2a',control=False))
        elif op=='data':data.extend(masks(DROP[10],56))
        elif op=='size':data.extend(masks(SIZE,FRONT[arg]))
        elif op=='code':data.extend(masks(arg))
        else:raise ValueError(op)
    assert test is not None and min(data)>0
    return data,test
