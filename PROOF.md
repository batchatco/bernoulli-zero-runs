# Guide to the checked proofs

## 1. Bernoulli grid

Write $\delta=2b+1$, $D=p-2$, and let $T$ translate the variable by 2. In [BernoulliSeed](lean/BernoulliSeed.lean), the Bernoulli polynomial $P_1(X)=B_D(X/2)$ is reduced coefficientwise. Only indices through $D$ occur. The difference formula, reflection and duplication give
$$
 TP_1-P_1=c_0X^{D-1},\qquad
 (X-j)^{2b-1}\mid P_1\quad(j=0,1,2).
$$
The vanishing coefficients at zero follow from the run and the odd Bernoulli zeros. The bound on the offset ensures that the difference term does not disturb the claimed orders.

[GridStep](lean/GridStep.lean) uses an unnormalized polynomial recurrence
$$
 P_{m+1}=(X-2m)P_m'-(D-m)P_m,\qquad
 TP_{m+1}=XP_m'-(D-m)P_m.
$$
The second identity follows initially by differentiating the seed identity. The two formulas propagate together by the product rule. The leading coefficient is multiplied by $m$, a unit throughout the iteration. Passing from level $m$ to $m+1$ loses at most one order, and the factor $X-2m$ preserves the old order at $2m$.

At level $b$, [GridFactors](lean/GridFactors.lean) gives
$$
 P_b=\left(\prod_{j=0}^{2b}(X-j)\right)^b
      \prod_{i=1}^{b-1}(X-2i)\,R.
$$
All nodes are distinct since $2b+1\le p-2$. If $e=\deg R$, then
$2p-1-\delta^2=2e$. In particular $e$ is even. The same argument includes $b=1$.

## 2. Strengthening by a polynomial comparison

Put $c=2b-2$, $d=D-b$, $u=(X+1)(X+2)$, $v=(X-c-1)(X-c-2)$, $M=uv$ and $Z=X(X-c)$. Here $c,d$ denote field elements. For $b\ge6$, [GridSplit](lean/GridSplit.lean) exhibits the common grid factor $G$ of $P_b$ and $TP_b$ so that
$$
 P_b=G(X-c)V,\quad TP_b=GXU,\qquad V=v^b R,\quad U=u^b TR.
$$
The linked differential equation implies
$$
 \big(G Z(U-V)\big)'=(d+1)G\big(XU-(X-c)V\big).
$$
At $0\le j<c$ use the integer representative of $c$ for the range. Write $G=(X-j)^q A$ with $A(j)\ne0$. The order $q$ is $b$ at zero and the odd sites, and $b+1$ at positive even sites. Cancel $(X-j)^{q-1}$, evaluate, differentiate and evaluate again. The endpoint gives $(b+1)U(0)=(b-d)V(0)$. At interior sites $U(j)=V(j)$.

Let $W(f,g)=f'g-fg'$ and $B=Z(MW(TR,R)+bW(u,v)(TR)R)$. The second interior identity in [GridLocal](lean/GridLocal.lean) is
$$
 (q+1)B(j)=(d+1)cM(j)(TR)(j)R(j).
$$
The factors $q,q+1,u(j),v(j)$ are units. This equation remains valid even when $R(j)=0$. In particular the proof needs no division by the odd-site values and covers the exceptional power-of-two case.

Comparing equal parities makes
$$
 C_*=(TB)MR-B(TM)(T^2R)
$$
vanish at $1,\dots,2b-5$. If $e<b$, a zero among $0,2,\ldots,2b-2$ propagates across all $b$ even sites by the endpoint and interior identities. That would contradict $\deg R=e$. Consequently $R(0),R(2),R(4)\ne0$, and $B(0)=0$ while $B(2)\ne0$. Thus $C_*(0)\ne0$. This is the nonvanishing test in [GridCompare](lean/GridCompare.lean).

For $H=M(TR)R$, the product $C_*TR=(TB)H-B(TH)$. Both $B$ and $H$ have degree at most $2e+4$. Leading-coefficient cancellation and the degree drop under finite difference give $\deg C_*\le 3e+6$ in [GridDegree](lean/GridDegree.lean). Hence $3e\ge2b-11$. This inequality is automatic if $e\ge b$ or $b\le5$. The [integer rounding step](lean/Strengthened.lean) uses evenness of $e$ and $2p-1-\delta^2=2e$.

## 3. Euler numbers and Eulerian roots

[EulerSeed](lean/EulerSeed.lean) starts with integral Euler polynomials and the defining convolution. [EulerGrid](lean/EulerGrid.lean) works in coordinates centered at the first odd grid point. Its signed shift propagates the roots, and the degree drops at least once per step. The $b$ sites of order $b$ force $b^2\le p-1-b$, giving the Euler bound.

[Simultaneous](lean/Simultaneous.lean) starts from $X^{w+a}$ and records Taylor coefficients at the prime-field translates. For each occurrence of an Eulerian root $\alpha$ it applies a finite sum of translations weighted by $1,\alpha,\ldots,\alpha^{p-1}$. The translation identity telescopes. The transformed polynomial loses one required factor and the grid gains one site. With $m=\sum_\alpha(L_\alpha+1-a)_+$, the resulting nonzero polynomial has at least $a(m+1)$ roots counted with multiplicity and degree at most $w+a$. The Lean proof uses Hasse coefficients throughout this step.

## 4. Terminal interpolation

[TerminalArithmetic](lean/TerminalArithmetic.lean) and [TerminalMoments](lean/TerminalMoments.lean) pair the carry moments with powers of the slope. With $a$ fixed, $u=xa$ changes the carry condition into the interval $[u]>[a]$. Bernoulli polynomial differencing evaluates the resulting power sums. For the top power the constant term is removed before reduction. This avoids reducing $B_{p-1}$ itself.

The [local expansion](lean/TerminalLocal.lean) and [triangular inversion](lean/TerminalTop.lean) give weights on the carry sites. [TerminalTriangle](lean/TerminalTriangle.lean) isolates each site by a product of three falling factorials of total degree $p-3$. Every weight is zero in the square system. The one-step extension in [TerminalLine](lean/TerminalLine.lean) then shows that one scalar condition suffices to kill the kernel one level below.

[TerminalSeries](lean/TerminalSeries.lean) constructs a witness by a triangular recurrence. Its first nonzero coordinate is $\delta_p-1$. [TerminalVertical](lean/TerminalVertical.lean) and [TerminalLift](lean/TerminalLift.lean) identify the coefficient conditions with polynomial divisibility and reconstruct the polynomial. This yields the exact $Y$-degree. The [boundary](lean/TerminalBoundary.lean), [symmetries](lean/TerminalSymmetry.lean), [rank descent](lean/TerminalRank.lean) and [extension of scalars](lean/TerminalExtension.lean) complete the result.

## 5. The least weight of a depth-two sum

For odd $3\le k\le p-2$ write

$$
H_p(k)=\sum_{1\le i<j<p}i^{-1}j^{1-k}\quad\text{in }\mathbb F_p.
$$

The identity `Seki.depth_two_sum_eq_bernoulliMod` in [MainBounds](lean/MainBounds.lean) gives $H_p(k)=B_{p-k}$ at every such weight. The denominator of $B_{p-k}$ is a unit since $2\le p-k\le p-3$. Thus $H_p(k)=0$ exactly when $p$ divides the numerator of $B_{p-k}$.

[DepthTwoGrid](lean/DepthTwoGrid.lean) takes the least Bernoulli witness from `exists_bernoulli_offset`. Applying the identity at the witness gives nonvanishing. Applying it at every smaller admissible weight gives minimality. The resulting `exists_least_nonzero_depth_two_harmonic_sum` uses finite sums directly and retains the full correction. Natural subtraction truncates at zero, so `((k - 12 + 5) / 6)` is $\max(0,\lceil(k-12)/6\rceil)$. This argument includes $p=5$ and allows the weight to vary with $p$.

## 6. Reading the statements

The [13 printed signatures](verification/statements.txt) use `Seki.Eulerian.A w` for the classical $A_{w+1}$. For interpolation the outer variable of the iterated polynomial ring is $Y$. A column indexed by $(n,d)$ in [TerminalMatrix](lean/TerminalMatrix.lean) represents $X^dY^{K-n-2}/(K-n-2)!$. At a slope $x$ the row indexed by $r$ equals $x(1-x)$ times the derivative of order $K-(p-1)/2-1-r$. Reversing these rows and scaling by units preserves rank. Extension of scalars keeps the original prime-field nodes.

For the original run bounds, [Graded](lean/Graded.lean) supplies the pairing estimate and [MainBounds](lean/MainBounds.lean) applies it to the three sequences. Their local audit is recorded in [native.log](verification/native.log).
