# Three disjoint monochromatic fours

Every red-blue edge coloring of the complete graph on 22 vertices contains three vertex-disjoint monochromatic copies of $K_4$. Their colors may differ. There is a coloring on 21 vertices with no such packing.

**[Read the three-page proof](paper.pdf)** · [LaTeX source](paper.tex) · [Lean lower bound](Packing.lean)

This is an unrefereed computer-assisted result. Lean checks the construction for the lower bound. The upper bound uses an exhaustive graph calculation in C++20 and Python. It does not require the two-copy result.

For many copies the threshold is known. Burr, Erdős and Spencer proved that $4m+8$ vertices give $m$ disjoint copies once $m$ is large enough, and that this is best possible. See the introduction of [Balogh, Freschi and Treglown](https://arxiv.org/abs/2502.13876). At $m=3$ that expression is 20, so three copies are still below the range where it holds.

## The computation

Two disjoint monochromatic fours leave a 14-vertex core. In a counterexample, neither four can form a disjoint pair of fours together with the core. Only 17 of the 130,816 possible cores admit an attachment of a red four satisfying that restriction. After one reduction by deletion, the two attachments can be paired in 4,504 ways for the same color and 528 ways for opposite colors.

In every case, three disjoint pairs among the new vertices can be completed to fours using reserved edges in the core. If the color of a pair is unknown, the program reserves disjoint edges for both colors. That covers every coloring of the edges between the attachments.

### Reproduce the upper bound

Use GCC with 128-bit integer support and Python 3.10 or later. Leave assertions enabled in both programs. The graph6 file is from [Brendan McKay's Ramsey graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html).

```sh
curl -fsSL https://users.cecs.anu.edu.au/~bdm/data/r44_14.g6.gz -o r44_14.g6.gz
gzip -dc r44_14.g6.gz > r14.g6
echo '0a2924525a85c48e955e866a822fc3d9b564ec2a9fbec154c919babe429fab3c  r14.g6' | sha256sum -c -
g++ -std=c++20 -O3 -march=native extend.cpp -o extend
./extend < r14.g6 > extensions.txt
python3 finish.py r14.g6 extensions.txt
```

The last line from `extend` on standard error should report 130,816 graphs, 17 with extensions, and 16,646 neighborhood multisets. Each output row contains a zero-based catalogue index and four red-neighborhood masks in nondecreasing order. The least significant bit denotes core vertex 0. The order of the catalogue matters.

```text
All 5032 cases passed. Counter({(1, 1): 4365, (0, 1): 528, (1, 2): 136, (1, 3): 3})
```

In each key the first entry is 1 for two red attachments and 0 for opposite colors. The second counts pairs whose colors were unknown in the first successful certificate.

### Regenerate the input independently

The following commands reproduce the same input using [nauty 2.9.3](https://pallini.di.uniroma1.it/) on Linux. `geng -k` excludes cliques of size four. The short [pruning test](no4.h) excludes independent sets of size four. The degree limits follow from $R(3,4)\le9$.

```sh
curl -fsSL https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz -o nauty2_9_3.tar.gz
echo '9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b  nauty2_9_3.tar.gz' | sha256sum -c -
tar xzf nauty2_9_3.tar.gz
cd nauty2_9_3
./configure
make geng labelg
gcc -O3 -march=native -DMAXN=WORDSIZE -DWORDSIZE=32 '-DPLUGIN="../no4.h"' \
    geng.c gtoolsW.o nautyW1.o nautilW1.o naugraphW1.o schreierW.o naurng.o -o regen
./regen -kd5D8 14 | ./labelg -q -g | LC_ALL=C sort > ../generated.g6
cd ..
cmp generated.g6 r14.g6
```

### Check the lower bound

With [elan](https://github.com/leanprover/elan) installed, use the pinned Lean and Mathlib 4.36.0 environment.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v Packing
```

`Packing.packing_bound` proves that a packing of $r$ fours needs at least $2r$ copies of the replaced vertex, for every internal coloring. `Packing.twenty_one` gives the counterexample on 21 vertices. The construction generalizes the lower example in [Two vertex-disjoint monochromatic K4s in K20](https://doi.org/10.5281/zenodo.21647654).

For nauty see B. D. McKay and A. Piperno, [Practical Graph Isomorphism, II](https://doi.org/10.1016/j.jsc.2013.09.003), Journal of Symbolic Computation 60 (2014), 94–112.
