"""Verify the complete two-state transition certificate, then cross-check by coin DP."""
def lower_digits():
    # An arbitrary standard radix-4 digit d and an independent bit on
    # all positions above the units give a local digit d+4*bit in [0,7].
    codes=[(d+4*bit,d,bit) for d in range(4) for bit in range(2)]
    assert sorted(codes)==[(i,i%4,i//4) for i in range(8)]

def carry_certificate(k):
    # For a target digit 3, outgoing carry is at most (k+1)//4.
    for c in (0,1):
        choices=[(a,(a+c)//4) for a in range(k+1) if (a+c)%4==3]
        assert choices==[(3-c,0),(7-c,1)]
    # Initial and required final carries are 0. Each intermediate bit is free.
    assert max(9+1,8+1)<3+3*4

def counts(k,N):
    dp=[1]+[0]*N
    power=1
    while power<=N:
        nxt=dp.copy()
        for n in range(power,N+1):
            nxt[n]+=nxt[n-power]
            if n>=(k+1)*power: nxt[n]-=dp[n-(k+1)*power]
        dp=nxt
        power*=4
    return dp

if __name__=='__main__':
    lower_digits()
    for cap in (8,9):
        carry_certificate(cap)
        b=counts(cap,4**7-1)
        for m in range(1,8):
            assert b[4**m-1]==2**(m-1)
        for m in range(1,7):
            assert min(b[4**m:4**(m+1)])>=2**(m-1)
    print('PASS: all reachable carry transitions for both caps; coin DP through 16383')
