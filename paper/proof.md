# A weighted three-color class of Erdős #23

**Scope.** Let a finite simple triangle-free graph have nonnegative vertex weights
of sum one and a proper three-coloring. At each vertex assume the weighted degrees
into the other two colors are equal. The three color masses need not be equal;
the common degree can vary from vertex to vertex. There is a bipartition whose
monochromatic edges have total product weight at most \(1/25\). Thus uniform
weights yield at most \(N^2/25\) deletions. This is **not** the general conjecture.

**Prior context.** The equal-cardinality, locally balanced case was already
proved in [certXiv 2612.00021](https://certxiv.org/abs/certxiv:2612.00021),
section “Balanced Three-Colorable Graphs in Leaf 3”, including a neighborhood
split of the type used below. See the [prior Lean theorem](https://github.com/adsor27/erdos23-lean4-reduction/blob/main/Erdos23/erdos23-3col-balanced-master.lean#L1632-L1639).
The theorem here removes the equal-class condition and works directly with
arbitrary vertex weights under local balance. This is a comparison of hypotheses,
not a claim of first priority or of optimality within this subclass.

## Proof

All averages are with respect to the given probability weights, independently
for distinct integration variables. Orient each edge from color \(i\) to \(i+1\)
modulo three; write \(e(u,v)\) for the directed indicator. The triangle-free
condition is exactly that there is no directed triangle, since all triangles
would have three colors. Write \(m(u)\) for the common weighted out- and
in-degree, \(\mu=\mathbb E m\) for the unordered edge mass, \(M=\mathbb E m^2\),
\(H=\mathbb E m^{3/2}\). The three oriented color-pair masses are all \(\mu/3\)
by summing balance in each color.

If \(\mu/3\le1/25\), separate one color from the others. If \(m(r)\ge3/10\),
separate the independent neighborhood of \(r\) from its complement, whose mass
is at most \(2/5\); weighted Mantel gives at most \(1/25\) edges there. (For a
triangle-free subgraph of mass \(T\), edge mass \(E\), degree \(d\), summing
the disjoint-neighborhood inequality over edges gives \(\int d^2\le TE\),
and \((2E)^2\le T\int d^2\).)

Otherwise pick a random root \(r\). Outside its color, separate neighbors and
non-neighbors of \(r\); put each vertex \(u\) in its color on its cheaper side.
Set
\[
 f=\mathbb E_v e(u,v)e(r,v),\quad
 g=\mathbb E_v e(v,u)e(v,r),\quad h=f+g.
\]
Both are zero for different colors. At fixed root the opposite color-pair
contributes its original edge mass minus all edges incident to neighbors of
the root. No edge is subtracted twice by triangle-freeness. Averaged over roots
this gives \(\mu/3-2M\). The root color contributes the average of
\(\min(h,2m(u)-h)\), extended by zero for other colors.
Since \(0\le h\le2m(u)\), the latter minimum is at most
\(2h-h^2/m(u)\le2h-4fg/m(u)\), interpreting zero-degree terms as zero.
Swapping sums gives \(\mathbb E h=2M\), hence mean total cost at most
\[
 \mu/3+2M-4K,\qquad K=\mathbb E_{r,u} f g/m(u).
\]

The key mixed moment is evaluated on directed two-edge paths. For \(b,c\),
put \(F(u)=e(u,b)e(c,u)\), \(s(u)=m(u)^{-1/2}\) (zero at zero) and
\(P=\mathbb E_u F,\ Q=\mathbb E_u Fs,\ R=\mathbb E_u Fs^2\).
Swapping four finite sums gives \(K=\mathbb E_{b,c} PR\).
By weighted Cauchy \(PR\ge Q^2\). A nonzero \(F\) forces
\(c\) to have color one after \(b\) and \(e(b,c)=0\). Let \(D\) be the
indicator of these two conditions. Thus \(Q=0\) off \(D\), giving for any
real \(t\), \(PR\ge 2tQ-t^2 D\). Here \(\mathbb E Q=H\) by local balance.
If the color masses are \(a,b,c\), then
\(\mathbb E D=ab+bc+ca-\mu\le1/3-\mu\). This is why equal class sizes are
unnecessary. Consequently \(K\ge 2tH-t^2(1/3-\mu)\).

Take \(t=19/80\). For \(0\le m\le3/10\),
\[
 2m^2-\tfrac{19}{10}m^{3/2}\le\tfrac9{1280}-\tfrac{37}{80}m.
\]
Indeed the right minus left is
\((4x-1)^2(9+72x-160x^2)/1280\), where \(x=\sqrt m\in[0,11/20]\).
Averaging, the mean cost is at most
\[
 \mu/3+9/1280-(37/80)\mu+4(19/80)^2(1/3-\mu).
\]
This is decreasing in \(\mu\); at \(3/25\) it equals
\(1/25-161/480000\). Some root attains at most the mean. This proves the
claim in every case.

**Boundary of the proof.** Without local balance, the color-pair masses need
not agree, the subtracted incidence moment uses the product of in- and out-degree
rather than their common square, and the path-average \(H\) acquires an imbalance
loss. No conclusion for arbitrary three-colorings or general graphs follows.

## Verification

Standalone Lean 4.25.0 with Mathlib v4.25.0, file `Tripartite.lean`.
Run `lake env lean Tripartite.lean` in a matching Mathlib environment.
The file checks the actual partition, including the weighted Mantel case and all
finite-sum identities, not just the scalar inequality.
The main declaration is `LocalBalance23.Graph.exact_bound`. Its printed
axioms are precisely `[propext, Classical.choice, Quot.sound]`.

