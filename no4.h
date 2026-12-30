/* nauty 2.9.3 geng -k already forbids K4. Also reject an independent
   set of size four through the last vertex. All earlier vertices
   passed this test in an induced subgraph. */
#define PREPRUNE independent_four
int independent_four(graph *g, int n, int maxn)
{
    (void)maxn;
    if (n < 4) return 0;
    setword a = ALLMASK(n - 1) & ~g[n-1];
    while (a) {
        int i;
        TAKEBIT(i, a);
        setword b = a & ~g[i];
        while (b) {
            int j;
            TAKEBIT(j, b);
            if (b & ~g[j]) return 1;
        }
    }
    return 0;
}
