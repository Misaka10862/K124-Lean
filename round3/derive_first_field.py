"""Rebuild the first-field obstruction and check its radical cover.
The supplied H is just an integer witness: no factorization or primality of H is assumed.
"""
from pathlib import Path
import sys,json,math
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).parent
H=3143108866931039878465698807628873783052523822401172726985222138722165422192324822824749960662981009252708440654430190799639432040915779135476577505719275229897299788574251578185697120691484544998434327977226475016341165469
FACTORS={3:2802,7:230,11:50,13:30,17:28,19:5,23:14,29:4,41:2,83:2,643:2,277036009:3}
def is_prime_trial(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%j for j in range(3,math.isqrt(n)+1,2))
def main():
    old=json.loads((ROOT/'classical_e3_recomputed.json').read_text())
    products={};digits={}
    for q in [2,5]:
        W=int((ROOT/f'e62/det_W{q}.txt').read_text());U,rem=divmod(W,2**550);assert rem==0 and U>0
        (ROOT/f'e62/U{q}.txt').write_text(str(U)+'\n');digits[str(q)]=len(str(U))
        products[q]=int(old['probes'][str(q)]['C'])*int(old['probes'][str(q)]['J'])*U
    G=math.gcd(products[2],products[5]);S=math.prod(p**v for p,v in FACTORS.items())
    assert all(p<2**31 and is_prime_trial(p) for p in FACTORS)
    R,rem=divmod(G,S);assert not rem and R>0 and H**3%R==0
    data={'G':str(G),'G_digits':len(str(G)),'small_prime_powers':{str(p):v for p,v in FACTORS.items()},'S':str(S),'R':str(R),'H':str(H),'H_digits':len(str(H)),'H_cubed_div_R':str(H**3//R),'U_digits':digits,'checked_G_equals_S_times_R':True,'checked_R_divides_H_cubed':True,'small_primality_method':'complete trial division through sqrt(p)','large_prime_factorization_used':False}
    (ROOT/'e62/radical_cover.json').write_text(json.dumps(data,indent=2)+'\n')
    (ROOT/'e62/reduced_candidate.txt').write_text(str(H)+'\n')
    print('EXACT RADICAL COVER PASS: G has',len(str(G)),'digits; all primes >= 2^31 divide H,',len(str(H)),'digits.')
    return data
if __name__=='__main__':main()
