"""A binary heap builder with conditional choices on blocks of up to 511 keys. Input keys must be distinct."""
HIGH, LOW, ISSUE = range(3)
B = 8
A_MARK, B_MARK = 5, 6
HELD = 7

def build_heap(a, trace=None):
    """Permute the list into a binary max heap. Return the key comparison count."""
    n = len(a)
    if n < 2:
        return 0
    # Indices are one-based. 0 denotes U, 1/2 denote D, 3/4 denote Q.
    mark = bytearray(n // 2 + 1)
    pending = bytearray(n // 32 + 1)
    cohort = bytearray(n // 32 + 1)
    count = 0

    def gt(x, y):
        nonlocal count
        count += 1
        return x > y

    def winner(i):
        if not mark[i]:
            mark[i] = 1 if gt(a[2*i-1], a[2*i]) else 2
        return 2*i + mark[i] - 1

    def reserved63(st):
        return st[0]=='U' and (st[1:16].startswith(('DDDd','ADDd','BDDd'))
                               or st[16:].startswith(('DDDd','ADDd','BDDd')))

    def visit(i, k, x, delay, vacant=False):
        # The flag moves with the block until the first call.
        if k>=6 and pending[i]:
            assert mark[i]==0 and not vacant
            pending[i]=0
            w=winner(i)
            b=w^1
            if not mark[w]:
                assert mark[b] in (1,2)
                p=winner(w)
                eligible=True
                if k==6:
                    st=string(p,4)
                    right=string(b,5)
                    eligible=(st[0]=='U' and
                              (right.startswith('DDDDd') or
                               (right.startswith('DDDDu') and st[1]==st[8]=='U')))
                if eligible:
                    take_left=gt(a[p-1],a[b-1])
                    if w%2:
                        exchange(w,b,k-1)
                        w,b=b,w
                    if take_left:
                        mark[i]=A_MARK
                    else:
                        a[w-1],a[b-1]=a[b-1],a[w-1]
                        mark[i]=B_MARK
                    if trace is not None:
                        trace['first',k,mark[i]]+=1
                    return extra(i,k,x,False)
        if k == 5 and pending[i]:
            assert mark[i] == 0 and not vacant
            pending[i] = 0
            w = winner(i)
            b = w ^ 1
            if mark[w] <= 2 and string(b,4).startswith(('DDDd','ADDd','BDDd')):
                p = winner(w)
                if rating('U'+string(p,3)+'UUuuUuu') <= 7:
                    take_left = gt(a[p-1],a[b-1])
                    if w % 2:
                        exchange(w,b,4)
                        w,b = b,w
                    if take_left:
                        mark[i] = A_MARK
                    else:
                        a[w-1],a[b-1] = a[b-1],a[w-1]
                        mark[i] = B_MARK
                    if trace is not None:
                        trace['first',k,mark[i]] += 1
                    return extra(i,k,x,False)
        if mark[i] in (A_MARK, B_MARK):
            assert 4 <= k <= B
            return extra(i, k, x, vacant)
        if mark[i] >= 3:
            t = 2*i + mark[i] - 3
            z = a[t-1]
            won = visit(t, k-1, x, k >= 4, True) == HIGH
            left = gt(a[t-1], a[(t ^ 1)-1])
            if won and left and gt(x, a[i-1]):
                a[t-1] = z
                return HIGH
            w = t if left else t ^ 1
            mark[i] = 1 + w % 2
            a[i-1] = z
            if k == 5:
                visit(i, k, z, True, True)
                return LOW
            return ISSUE

        if k == 1 and delay and not mark[i]:
            assert not vacant
            l = 2*i
            larger = gt(x, a[l-1])
            if larger and gt(x, a[i-1]):
                return HIGH
            a[i-1], a[l] = a[l], x
            mark[i] = 2 if larger else 1
            return ISSUE

        w = winner(i)
        if k == 1:
            if not gt(x, a[w-1]):
                a[i-1], a[w-1] = a[w-1], x
                mark[i] = 0
                return LOW
        else:
            promoted = a[w-1]
            state = visit(w, k-1, x, delay)
            if state != HIGH:
                a[i-1] = promoted
                mark[i] = 3 + w % 2 if state == ISSUE else 0
                return LOW
        if vacant:
            a[i-1] = x
            return HIGH
        if gt(x, a[i-1]):
            return HIGH
        a[i-1] = x
        return LOW

    def extra(i, k, x, vacant):
        # Root r, then guard s, then an open group of M(k-1)-1 keys competing
        # with the other M(k-1). In A the open group wins. In B it loses.
        case_b = mark[i] == B_MARK
        side = 2*i + int(case_b)
        other = side ^ 1
        guard = a[side-1]
        if trace is not None:
            trace[k, 'B_visit' if case_b else 'A_visit'] += 1
        # Use a vacancy below the guard. This also handles an E4 child inside E5.
        state = visit(side, k-1, x, True, True)
        if state != HIGH:
            assert state == LOW
            a[i-1] = guard
            mark[i] = 1
            return LOW
        a[side-1] = guard
        if case_b and gt(a[other-1], x):
            a[i-1], a[side-1] = guard, x
            mark[i] = 1
            return LOW
        # x exceeds both maxima. Preserve the extra comparison.
        if not gt(x, guard):
            a[i-1], a[side-1] = guard, x
            return LOW
        if vacant:
            a[i-1] = x
            return HIGH
        if gt(x, a[i-1]):
            return HIGH
        a[i-1] = x
        return LOW

    def early(side,x):
        # A 14 with known winning seven j. Test x against the other
        # seven before x against t. Return HIGH or LOW.
        j=winner(side)
        b=j^1
        t=a[j-1]
        k=winner(j)
        old=a[k-1]
        result=visit(k,1,x,False)
        if result==LOW:
            a[j-1],a[side-1]=old,t
            mark[j]=mark[side]=0
            return LOW
        assert result==HIGH
        over=gt(x,a[b-1])
        if over and gt(x,t):
            a[side-1]=x
            return HIGH
        a[j-1],a[side-1]=x,t
        mark[side]=1+(j if over else b)%2
        return LOW


    def exchange(i,j,depth):
        for d in range(depth+1):
            for z in range(1<<d):
                p=(i<<d)+z
                q=(j<<d)+z
                a[p-1],a[q-1]=a[q-1],a[p-1]
                if depth-d >= 5:
                    pending[p],pending[q] = pending[q],pending[p]
                if d<depth:
                    mark[p],mark[q]=mark[q],mark[p]

    def rotated(i):
        # Left W22 has a loose key. Right is a completed 15.
        w,v=2*i,2*i+1
        x,u=a[w-1],a[v-1]
        if gt(a[winner(w)-1],u):
            state=early(w,x)
            mark[i]=A_MARK if state==HIGH else 1
            if trace is not None:
                trace['early',state]+=1
        else:
            # Put the group that will receive x on the right.
            skip=kind15(v)==18
            q=2 if skip else kind7(winner(v))
            if skip and trace is not None:
                trace['skip']+=1
            if trace is not None:
                trace['choice',q]+=1
            if q==2:
                exchange(w,v,3)
            j=winner(v)
            t=a[j-1]
            state=visit(j,2,x,q in (2,3))
            a[w-1]=u
            if state==HIGH:
                a[v-1]=x
                mark[i]=B_MARK if gt(x,u) else 1
            else:
                a[v-1]=t
                mark[v]=3+j%2 if state==ISSUE else 0
                mark[i]=1
        visit(i,4,a[i-1],True,True)

    def guarded(i,k):
        # Left belongs to the first class, right to the second.
        w,v=2*i,2*i+1
        if winner(i)==w:
            p=winner(w)
            if gt(a[p-1],a[v-1]):
                mark[i]=A_MARK
            else:
                # The larger root stays on the left for E0.
                # For E1 exchange just the roots, not the lower groups.
                a[w-1],a[v-1]=a[v-1],a[w-1]
                mark[i]=B_MARK
        if trace is not None:
            trace['route',k,mark[i]]+=1
        visit(i,k,a[i-1],True,True)

    def string(i,k):
        if k==1:
            return 'd' if mark[i] else 'u'
        l=string(2*i,k-1)
        r=string(2*i+1,k-1)
        if mark[i]==A_MARK:
            return 'A'+l+r
        if mark[i]==B_MARK:
            return 'B'+r+l
        if mark[i]==0:
            return 'U' +max(l,r)+min(l,r)
        if mark[i] in (2,4):
            l,r=r,l
        return ('D' if mark[i]<=2 else 'Q')+l+r

    def rating(st):
        if any(st[j]!='U' for j in (0,1,8)):
            return 100
        scores={'Uuu':0,'Uud':2,'Udd':4,'Qdu':1,'Qdd':3}
        return sum(scores.get(st[j:j+3],100) for j in (2,5,9,12))

    def category_of(st):
        if len(st)==15:
            if st.startswith('DUUuuUuu'):
                return 0
            return 1 if st.startswith(('DDDd','ADDd','BDDd')) else 2
        assert len(st)==31
        if st.startswith('U') and rating(st[1:16])+rating(st[16:])<=8:
            return 0
        return 1 if st.startswith('DDDD') else 2

    def category(i,k):
        if k<=5:
            return category_of(string(i,k))
        if cohort[i]==1 and not mark[i]:
            return 0
        if cohort[i]==2 and mark[i] in (1,2):
            return 1
        return 2

    def upper_layer(l,r,k):
        from collections import Counter,defaultdict
        # Labels are needed only during this grouping. Use the provenance
        # byte on input and assign the next byte after the ordinary merge.
        def label(i):
            st=string(i,k)
            c=category_of(st) if k==5 else category(i,k)
            if c==2:
                if k==5 and st[0]=='U' and not pending[i]:
                    c=3 if rating(st[1:16])+rating(st[16:])==9 else 4
                if k>=6 and cohort[i]==2 and not mark[i]:
                    c=4
            return c,st
        labels=[label(i) for i in range(l,r)]
        counts=Counter(labels)
        types=sorted(counts)
        def size(c):
            return sum(counts[t] for t in types if t[0]==c)
        p=min(size(0),size(1))
        def sample(c):
            z=size(c)
            total=0
            for t in types:
                if t[0]!=c:continue
                prev=total
                total+=counts[t]
                amount=total*p//z-prev*p//z
                counts[t]-=amount
                yield from [t]*amount
        targets=[]
        if p:
            for x,y in zip(sample(0),sample(1)):
                targets.extend((x,y))
        assert len(targets)==2*p
        def remaining(classes):
            return [t for t in types if t[0] in classes for _ in range(counts[t])]
        m=remaining((0,3))
        v=remaining((4,))
        if k==5 and v:
            # The conditional choice at height six uses the joint law.
            # Realize the product up to bounded rounding by unordered pairs.
            size_v=len(v)
            tmp=[(t,counts[t]) for t in types if t[0]==4]
            v=[]
            for j,(x,u) in enumerate(tmp):
                if u<2:continue
                amt=u*u//(2*size_v)
                v.extend([x,x]*amt)
                counts[x]-=2*amt
                for y,z in tmp[:j]:
                    amt=u*z//size_v
                    if amt:
                        v.extend([x,y]*amt)
                        counts[x]-=amt
                        counts[y]-=amt
            assert all(counts[t]>=0 for t,z in tmp)
            v.extend(remaining((4,)))
            assert len(v)==size_v
        # At most one leftover per cohort goes to the neutral pool.
        targets.extend(m[:2*(len(m)//2)])
        targets.extend(v[:2*(len(v)//2)])
        targets.extend(m[2*(len(m)//2):])
        targets.extend(v[2*(len(v)//2):])
        targets.extend(remaining((1,2)))
        assert len(targets)==r-l
        # A type occurs in a bounded number of runs of stride 1 or 2.
        # Store each run by its endpoints. A swap fixes a destination.
        runs=defaultdict(list)
        for j,t in enumerate(targets):
            q=runs[t]
            if q and j-q[-1][1] in (1,2) and (q[-1][0]==q[-1][1] or j-q[-1][1]==q[-1][2]):
                q[-1][2]=j-q[-1][1]
                q[-1][1]=j
            else:
                q.append([j,j,1])
        for i,t in enumerate(targets):
            while labels[i]!=t:
                u=labels[i]
                q=runs[u]
                start,j,step=q[-1]
                if j==start:q.pop()
                else:q[-1][1]-=step
                if labels[j]==u:continue
                exchange(l+i,l+j,k)
                labels[i],labels[j]=labels[j],labels[i]
        for j,i in enumerate(range(l//2,r//2)):
            if j<p:
                cohort[i]=0
                guarded(i,k+1)
                continue
            cohort[i]=(1 if j<p+len(m)//2 else
                       2 if j<p+len(m)//2+len(v)//2 else 0)
            merge(i,k+1)
            if cohort[i]==2 and not mark[i]:
                # Both inputs had U. Only the visited child can now have D.
                if any(mark[j] in (1,2) for j in (2*i,2*i+1)):
                    assert sum(mark[j] in (1,2) for j in (2*i,2*i+1))==1
                    cohort[i]=0
                    pending[i]=1

    def pair_layer(l,r,k):
        assert category(l,k) in (0,1,2)
        if k>=5:
            upper_layer(l,r,k)
            return
        from collections import Counter
        counts=Counter(string(i,k) for i in range(l,r))
        types=sorted(counts)
        ids={t:i for i,t in enumerate(types)}
        targets=[]
        def put(t,u,count):
            if count:
                targets.extend([ids[t],ids[u]]*count)
                counts[t]-=count
                counts[u]-=count
                assert min(counts[t],counts[u])>=0
        # Select a proportional sample on the more frequent side.
        left=[t for t in types if category_of(t)==0]
        right=[t for t in types if category_of(t)==1]
        m=sum(counts[t] for t in left)
        n=sum(counts[t] for t in right)
        p=min(m,n)
        if p:
            def sample(group,z):
                old=0
                for t in group:
                    new=old+counts[t]
                    yield from [t]*(new*p//z-old*p//z)
                    old=new
            # Round proportional quotas within each row, preserving both totals.
            a=Counter(sample(left,m))
            b=Counter(sample(right,n))
            ax=a.copy()
            bx=b.copy()
            for x,u in ax.items():
                for y,v in bx.items():
                    h=u*v//p
                    put(x,y,h)
                    a[x]-=h
                    b[y]-=h
            for x,y in zip(a.elements(),b.elements()):
                put(x,y,1)
            assert len(targets)==2*p
        m=r-l-2*p
        if m:
            tmp=[(t,counts[t]) for t in types if counts[t]]
            for j,(x,u) in enumerate(tmp):
                put(x,x,u*u//(2*m))
                if u==1:
                    continue
                for y,v in tmp[:j]:
                    put(x,y,u*v//m)
            for t in types:
                targets.extend([ids[t]]*counts[t])
        assert len(targets)==r-l
        # There are only finitely many state strings for k <= 5.
        def label(j):
            return ids[string(j,k)]
        rearrange(l,r,label,targets.__getitem__,k,len(types))
        for i in range(l//2,r//2):
            if i<l//2+p:
                guarded(i,k+1)
            else:
                merge(i,k+1)

    def finish(i, k):
        if k <= 1:
            return
        if mark[i] in (A_MARK, B_MARK):
            mark[i] -= 4
        if mark[i] >= 3:
            t = 2*i + mark[i] - 3
            visit(t, k-1, a[t-1], k >= 4, True)
            mark[i] = 0
        finish(2*i, k-1)
        finish(2*i+1, k-1)

    def shape(i):
        k = (n // i).bit_length() - 1
        return k, ((i+1) << k) <= n+1

    def merge(i, k):
        x = a[i-1]
        if k <= B:
            visit(i, k, x, k >= 4, True)
            return
        p = i
        while p <= (n >> (B+1)):
            p = winner(p)
        prev = a[p-1]
        if shape(p) == (B, True):
            high = visit(p, B, x, True) == HIGH
        else:
            # Boundary subtree outside the perfect B-blocks.
            high = gt(x, prev)
            if not high:
                a[p-1] = x
                ordinary(p)
        if high:
            p //= 2
            while p != i and gt(x, a[p-1]):
                p //= 2
            if p == i:
                return
            prev, a[p-1] = a[p-1], x
        while p != i:
            p //= 2
            mark[p] = 0
            prev, a[p-1] = a[p-1], prev

    def ordinary(i):
        j = i
        while 2*j <= n:
            j = 2*j if 2*j == n else winner(j)
        x = a[i-1]
        while j != i and gt(x, a[j-1]):
            j //= 2
        while j != i:
            a[j-1], x = x, a[j-1]
            j //= 2
            mark[j] = 0
        a[j-1] = x

    def kind7(i):
        if mark[i]:
            return int(bool(mark[winner(i) ^ 1]))
        return 2 + bool(mark[2*i]) + bool(mark[2*i+1])

    def kind15(i):
        if mark[i]:
            w = winner(i)
            return 25 + 5*kind7(w) + kind7(w ^ 1)
        x, y = kind7(2*i), kind7(2*i+1)
        return 5*min(x,y) + max(x,y)

    def rearrange(lo, hi, kind, target, depth, types):
        # One cursor per type, and each swap fixes a slot.
        cursor = [lo]*types
        for i in range(lo, hi):
            goal = target(i-lo)
            while kind(i) != goal:
                r = kind(i)
                j = cursor[r]
                while target(j-lo) != r or kind(j) == r:
                    j += 1
                cursor[r] = j+1
                exchange(i,j,depth)

    def group():
        lo = (n >> (B+1))+1
        hi = (n+1) >> B
        if lo >= hi:
            return 0, 0
        l, r = lo << (B-2), hi << (B-2)
        counts = [0]*5
        # Uniform bits already paid for by the original triple merges.
        # Canonicalize the two leaves before the triple is filled.
        bits = 2*(hi-lo).bit_length()
        seed = 0
        assert r-l >= bits
        for i in range(l, r):
            if i-l < bits:
                j = 4*i
                flip = gt(a[j],a[j-1])
                seed = 2*seed+int(flip)
                if flip:
                    a[j],a[j-1] = a[j-1],a[j]
                mark[2*i] = 1
            merge(2*i, 1)
            merge(2*i+1, 1)
            merge(i, 2)
            counts[kind7(i)] += 1
        n_pairs = (r-l)//2
        x = min(counts[0], counts[3], (999*4*n_pairs)//21000)
        counts[0] -= x
        counts[3] -= x


        def runs(counts, i):
            for t, c in enumerate(counts):
                if i < c:
                    return t
                i -= c
            raise AssertionError('bad block index')

        def plan(i):
            if i < 2*x:
                return 3*(i % 2)
            return runs(counts, i-2*x)

        rearrange(l, r, kind7, plan, 2, 5)
        # Hold exactly the 22 groups, except if more than half.
        l,r=l//2,r//2
        held=0
        kinds=[0]*51
        for i in range(l,r):
            j=winner(i)
            if held < (r-l)//2 and kind7(j)==kind7(j^1)==2:
                held+=1
                mark[i]+=HELD
            else:
                merge(i,3)
                kinds[kind15(i)]+=1

        chosen=[0]*51
        left=held
        for k in sorted(range(50),key=lambda t:(t==13,t==18,t)):
            chosen[k]=min(left,kinds[k])
            left-=chosen[k]
            kinds[k]-=chosen[k]
        assert left==0
        mixed=min(kinds[13],kinds[18])
        kinds[13]-=mixed
        kinds[18]-=mixed

        def category(i):
            return 50 if mark[i]>HELD else kind15(i)
        def target(i):
            if i<2*held:
                return runs(chosen,i//2) if i%2 else 50
            i-=2*held
            if i<2*mixed:
                return 13+5*(i%2)
            return runs(kinds,i-2*mixed)
        rearrange(l,r,category,target,3,51)
        l,r=l//2,r//2
        for i in range(l,r):
            if i<l+held:
                mark[2*i]-=HELD
                rotated(i)
            else:
                merge(i,4)
        pair_layer(l,r,4)
        for i in range(l//2,r//2):
            pending[i] = reserved63(string(i,5))
        for k in range(5,B):
            l,r=l//2,r//2
            pair_layer(l,r,k)

        # Cyclic rotation by three reversals.
        def reverse(start, end):
            while start+1 < end:
                end -= 1
                for d in range(B+1):
                    for t in range(1 << d):
                        u, v = (start << d)+t, (end << d)+t
                        a[u-1], a[v-1] = a[v-1], a[u-1]
                        if B-d >= 5:
                            pending[u],pending[v] = pending[v],pending[u]
                        if d < B:
                            mark[u], mark[v] = mark[v], mark[u]
                start += 1
        offset = seed % (hi-lo)
        if offset:
            reverse(lo, lo+offset)
            reverse(lo+offset, hi)
            reverse(lo, hi)
        return lo, hi

    first, last = group()
    for i in range(n//2, 0, -1):
        if any((first << d) <= i < (last << d) for d in range(B)):
            continue
        if i <= n >> (B+1):
            merge(i, B+1)
        else:
            ordinary(i)
    for i in range(first,last):
        finish(i,B)
    return count

if __name__ == '__main__':
    import itertools
    from random import Random
    rng = Random(5297)

    def check(x):
        expected = sorted(x)
        cost = build_heap(x)
        assert sorted(x) == expected
        assert all(x[(j-1)//2] > x[j] for j in range(1,len(x)))
        return cost

    for n in range(8):
        total = sum(check(list(p)) for p in itertools.permutations(range(n)))
    assert total == 149*5040//21
    for n in [*range(258), 510, 511, 512, 513, 766, 767, 768, 1023, 1024, 1701,
              4095, 4096, 14354, 32767, 65535, 70001]:
        x = list(range(n))
        check(x.copy())
        check(x[::-1])
        for _ in range(3):
            rng.shuffle(x)
            check(x.copy())
    print('All heap and permutation tests passed.')
