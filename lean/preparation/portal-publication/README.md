# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An explicit two-sphere of chiral collision events

## Original statement

    Take $G$, parity $\mathcal P$ and chirality as in the main theorem ($G=SO^+(1,3)\times S_2(pq)\times S_2(ab)$; $e$ is chiral iff $ge\ne\mathcal Pe$ for all $g\in G$). For $v=(s,t,d)\in\mathbb R^3$ with $s^2+t^2+d^2=1$, put $A=\sqrt{4+t}$, $B=\sqrt{4-t}$ and $p=(30,0,0,1)$, $q=(20,0,0,-1)$, $a_v=(10+s,A,0,d)$, $b_v=(10-s,0,B,-d)$, $e_v=(p,q,a_v,b_v)$. Claim: for every such $v$, every $\Lambda\in SO^+(1,3)$ and every allowed exchange $\sigma$, $(\Lambda,\sigma)e_v\ne\mathcal Pe_v$; that is, $e_v$ is chiral.

## Source or original work

    Mathesis: chiral-event-parity-minimality, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23934999-the-2-9-conjecture-of-lester-haddadin-and-gripaios-arxiv-2008-05206v6-three/blob/113ea768afbf33e2e6eb705a04509c16c222b4aa/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 4718..4767 sha256 09aaaf2c1bfae162fc119ae8643b8325e31b2bb9476de2c30e46b2e27924e0fd; quote_2: bytes 4011..4103 sha256 6184aa818c30a1d5efc296279d7c5f4ad0fbeb40dc28e813eb2eb7a67af83a86; quote_3: bytes 4155..4253 sha256 f1bf6af1c02c6ce0bb4b1920b6a152dd0068b9d371a13866922ba0ec172c19c6
    Mathesis target: mathesis-papers/10.5281-zenodo.23934999-the-2-9-conjecture-of-lester-haddadin-and-gripaios-arxiv-2008-05206v6-three/direct-1f4b86d1e74e418c1d624528
    Source SHA-256: f05266dc2f52003897185076ab586213943746d819f2b869f3d82e573a7ed5f1
    Target SHA-256: 871ffe53df2c0392215c14c8b02120f6fc14a7f6f36943063ea87957dd634fb7
    Public package SHA-256: ac201d19890a07edb010dc7ad0e7c6c61a53361c94702dc45f1b598604cfcbd8

## Definitions and assumptions

    definitions: For $v=(s,t,d)$ with $s^2+t^2+d^2=1$: $A=\sqrt{4+t}$, $B=\sqrt{4-t}$, $p=(30,0,0,1)$, $q=(20,0,0,-1)$, $a_v=(10+s,A,0,d)$, $b_v=(10-s,0,B,-d)$, $e_v=(p,q,a_v,b_v)$. Chirality with respect to $G=SO^+(1,3)\times S_2(pq)\times S_2(ab)$ and parity $\mathcal P$ as in §1: $ge\ne\mathcal Pe$ for all $g\in G$.
    
    domains: $s,t,d\in\mathbb R$ with $s^2+t^2+d^2=1$.
    
    quantifiers: For all $(s,t,d)\in S^2$, for all $\Lambda\in SO^+(1,3)$ and all allowed exchanges $\sigma$: $(\Lambda,\sigma)e_v\ne\mathcal Pe_v$.
    
    assumptions: $s^2+t^2+d^2=1$.
    
    boundaries: All points of the sphere included, including $t=\pm1$ where $A$ or $B$ equals $\sqrt3$ and the poles $s=\pm1$, $d=\pm1$.
    
    nonvacuity: The sphere is nonempty, e.g. $v=(1,0,0)$ gives $p=(30,0,0,1),q=(20,0,0,-1),a=(11,2,0,0),b=(9,0,2,0)$.
    
    prerequisites: Elementary Lorentz linear algebra: preservation of squared norms, structure of Minkowski isometries fixing the time–longitudinal plane (restriction to the transverse plane lies in O(2)).
