#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>

// Unconstrained Simulated Annealing with SMOOTH exact closed-walk count energy:
//   E(G) = sum_{t=2}^{k} w_t * tr(A^t)
// Since A >= 0 and A_{uu} = 0, tr(A^t) == 0 for all 2 <= t <= k  <==>  girth(G) >= k + 1.
// Unlike binary indicator energy, removing ANY single short cycle strictly reduces E(G).

struct Digraph {
    int n, r, k;
    uint64_t adj[64];
    uint64_t radj[64]; // reverse adjacency for fast t=2,3

    void rebuild_radj() {
        for (int u = 0; u < n; ++u) radj[u] = 0;
        for (int u = 0; u < n; ++u) {
            uint64_t m = adj[u];
            while (m) {
                int v = __builtin_ctzll(m);
                m &= (m - 1);
                radj[v] |= (1ULL << u);
            }
        }
    }

    // Fast exact weighted closed-walk count:
    // For k == 3: O(n * r) bitset popcounts!
    // For k <= 6: exact integer matrix-vector / walk counts (capped to avoid overflow).
    double energy() const {
        if (k == 3) {
            long long c2 = 0, c3 = 0;
            for (int u = 0; u < n; ++u) {
                c2 += __builtin_popcountll(adj[u] & radj[u]);
                uint64_t m = adj[u];
                uint64_t ru = radj[u];
                while (m) {
                    int v = __builtin_ctzll(m);
                    m &= (m - 1);
                    c3 += __builtin_popcountll(adj[v] & ru);
                }
            }
            return 3.0 * (double)c2 + 1.0 * (double)c3;
        }
        // General k <= 6: exact integer trace tr(A^t)
        // Use uint32_t matrix W[u][v] = #walks of length t from u to v
        static uint32_t W[64][64], W2[64][64];
        int out_list[64][32];
        int out_deg[64];
        for (int u = 0; u < n; ++u) {
            uint64_t m = adj[u];
            int c = 0;
            while (m) {
                int v = __builtin_ctzll(m);
                m &= (m - 1);
                out_list[u][c++] = v;
            }
            out_deg[u] = c;
        }

        double e = 0.0;
        // t = 2: exact via bitsets
        long long c2 = 0;
        for (int u = 0; u < n; ++u) c2 += __builtin_popcountll(adj[u] & radj[u]);
        e += 10.0 * (double)c2;
        if (k == 2) return e;

        // Initialize W = A (walks of length 1)
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) W[u][v] = 0;
            for (int i = 0; i < out_deg[u]; ++i) W[u][out_list[u][i]] = 1;
        }

        for (int t = 2; t <= k - 1; ++t) {
            // Compute tr(A^{t+1}) = sum_{u, v} W[u][v] * (v -> u)? Wait:
            // W holds A^{t-1} initially for t=2 -> W = A.
            // Let's compute W_next = W * A (walks of length t), then tr(A^t) = sum W_next[u][u],
            // AND at the final step t = k-1 we can directly compute tr(A^k) = sum_{u, w in radj[u]} W_next[u][w]!
            for (int u = 0; u < n; ++u) {
                for (int v = 0; v < n; ++v) W2[u][v] = 0;
                for (int w = 0; w < n; ++w) {
                    uint32_t val = W[u][w];
                    if (!val) continue;
                    const int *ol = out_list[w];
                    int deg = out_deg[w];
                    for (int i = 0; i < deg; ++i) {
                        W2[u][ol[i]] += val;
                    }
                }
            }
            // Now W2 = A^t
            if (t >= 3) {
                long long tr = 0;
                for (int u = 0; u < n; ++u) tr += W2[u][u];
                double weight = std::pow(2.5, (double)(k - t));
                e += weight * (double)tr;
            }
            if (t == k - 1) {
                // Compute tr(A^k) = sum_{u} sum_{w in radj[u]} W2[u][w]
                long long trk = 0;
                for (int u = 0; u < n; ++u) {
                    uint64_t m = radj[u];
                    while (m) {
                        int w = __builtin_ctzll(m);
                        m &= (m - 1);
                        trk += W2[u][w];
                    }
                }
                e += 1.0 * (double)trk;
            } else {
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v) W[u][v] = W2[u][v];
            }
        }
        return e;
    }

    int shortest_cycle_le_k() const {
        uint64_t reach[64];
        for (int u = 0; u < n; ++u) reach[u] = adj[u];
        for (int t = 2; t <= k; ++t) {
            uint64_t next_r[64];
            for (int u = 0; u < n; ++u) {
                uint64_t cur = reach[u];
                uint64_t nxt = 0;
                while (cur) {
                    int v = __builtin_ctzll(cur);
                    cur &= (cur - 1);
                    nxt |= adj[v];
                }
                next_r[u] = nxt;
                if ((nxt >> u) & 1ULL) return t;
            }
            for (int u = 0; u < n; ++u) reach[u] = next_r[u];
        }
        return k + 1;
    }

    void init_random(std::mt19937_64 &rng) {
        std::vector<int> pool(n - 1);
        for (int u = 0; u < n; ++u) {
            int idx = 0;
            for (int v = 0; v < n; ++v) if (v != u) pool[idx++] = v;
            std::shuffle(pool.begin(), pool.end(), rng);
            uint64_t mask = 0;
            for (int i = 0; i < r; ++i) mask |= (1ULL << pool[i]);
            adj[u] = mask;
        }
        rebuild_radj();
    }

    void init_perturbed_circulant(std::mt19937_64 &rng, int perturbs) {
        for (int u = 0; u < n; ++u) {
            uint64_t mask = 0;
            for (int step = 1; step <= r; ++step) {
                mask |= (1ULL << ((u + step) % n));
            }
            adj[u] = mask;
        }
        uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        for (int p = 0; p < perturbs; ++p) {
            int u = rng() % n;
            uint64_t out = adj[u];
            uint64_t non = (all_mask ^ out) & ~(1ULL << u);
            int oi = rng() % r, ni = rng() % (n - 1 - r);
            int v = -1, w = -1;
            uint64_t tmp = out;
            for (int i = 0; i <= oi; ++i) { v = __builtin_ctzll(tmp); tmp &= (tmp - 1); }
            tmp = non;
            for (int i = 0; i <= ni; ++i) { w = __builtin_ctzll(tmp); tmp &= (tmp - 1); }
            adj[u] ^= (1ULL << v) | (1ULL << w);
        }
        rebuild_radj();
    }
};

struct Result {
    double best_e;
    int best_girth;
    double uphill_rate_early;
    double uphill_rate_late;
    bool found;
};

Result run_sa(int n, int r, int k, int restarts, int steps_per_restart, uint64_t seed) {
    std::mt19937_64 rng(seed);
    double global_best_e = 1e30;
    int global_best_g = 0;
    long long up_prop_early = 0, up_acc_early = 0;
    long long up_prop_late = 0, up_acc_late = 0;
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);

    for (int rep = 0; rep < restarts; ++rep) {
        Digraph G;
        G.n = n; G.r = r; G.k = k;
        if (rep % 2 == 0) G.init_random(rng);
        else G.init_perturbed_circulant(rng, n / 2);

        double cur_e = G.energy();
        if (cur_e < global_best_e) {
            global_best_e = cur_e;
            global_best_g = G.shortest_cycle_le_k();
        }
        if (cur_e == 0.0) {
            return {0.0, k + 1, 0.0, 0.0, true};
        }

        double T0 = std::max(5.0, cur_e * 0.05);
        double T1 = 0.15;
        for (int step = 0; step < steps_per_restart; ++step) {
            double frac = (double)step / (double)steps_per_restart;
            double T = T0 * std::pow(T1 / T0, frac);

            int u = rng() % n;
            uint64_t out = G.adj[u];
            uint64_t non = (all_mask ^ out) & ~(1ULL << u);
            int oi = rng() % r;
            int ni = rng() % (n - 1 - r);
            int v = -1, w = -1;
            uint64_t tmp = out;
            for (int i = 0; i <= oi; ++i) { v = __builtin_ctzll(tmp); tmp &= (tmp - 1); }
            tmp = non;
            for (int i = 0; i <= ni; ++i) { w = __builtin_ctzll(tmp); tmp &= (tmp - 1); }

            // Apply move u->v becomes u->w
            G.adj[u] ^= (1ULL << v) | (1ULL << w);
            G.radj[v] ^= (1ULL << u);
            G.radj[w] ^= (1ULL << u);

            double new_e = G.energy();
            double de = new_e - cur_e;

            bool accept = false;
            if (de <= 0.0) {
                accept = true;
            } else {
                if (frac < 0.3) up_prop_early++;
                else if (frac > 0.7) up_prop_late++;
                double p = std::exp(-de / T);
                double u01 = (double)(rng() >> 11) * (1.0 / 9007199254740992.0);
                if (u01 < p) {
                    accept = true;
                    if (frac < 0.3) up_acc_early++;
                    else if (frac > 0.7) up_acc_late++;
                }
            }

            if (accept) {
                cur_e = new_e;
                if (cur_e < global_best_e) {
                    global_best_e = cur_e;
                    global_best_g = G.shortest_cycle_le_k();
                    if (cur_e == 0.0) {
                        double er = up_prop_early ? (double)up_acc_early / up_prop_early : 0.0;
                        double lr = up_prop_late ? (double)up_acc_late / up_prop_late : 0.0;
                        return {0.0, k + 1, er, lr, true};
                    }
                }
            } else {
                G.adj[u] ^= (1ULL << v) | (1ULL << w);
                G.radj[v] ^= (1ULL << u);
                G.radj[w] ^= (1ULL << u);
            }
        }
    }
    double er = up_prop_early ? (double)up_acc_early / up_prop_early : 0.0;
    double lr = up_prop_late ? (double)up_acc_late / up_prop_late : 0.0;
    return {global_best_e, global_best_g, er, lr, false};
}

int main() {
    struct Task { int n, r, k, restarts, steps; const char *tag; };
    std::vector<Task> tasks = {
        // Calibration controls (known SAT at n = k*r + 1)
        {10, 3, 3, 8, 30000, "CAL_SAT(k=3,r=3,n=10)"},
        {13, 4, 3, 8, 40000, "CAL_SAT(k=3,r=4,n=13)"},
        {16, 5, 3, 8, 50000, "CAL_SAT(k=3,r=5,n=16)"},
        {17, 4, 4, 6, 15000, "CAL_SAT(k=4,r=4,n=17)"},
        {21, 4, 5, 6, 10000, "CAL_SAT(k=5,r=4,n=21)"},
        {25, 4, 6, 6, 8000,  "CAL_SAT(k=6,r=4,n=25)"},
        // Conjecture boundary n = k*r (k=3, girth>=4)
        {9,  3, 3, 8, 30000, "BOUND(k=3,r=3,n=9)"},
        {12, 4, 3, 8, 40000, "BOUND(k=3,r=4,n=12)"},
        {15, 5, 3, 8, 50000, "BOUND(k=3,r=5,n=15)"},
        {18, 6, 3, 8, 60000, "BOUND(k=3,r=6,n=18)"},
        {21, 7, 3, 8, 60000, "BOUND(k=3,r=7,n=21)"},
        {24, 8, 3, 8, 60000, "BOUND(k=3,r=8,n=24)"},
        {27, 9, 3, 8, 50000, "BOUND(k=3,r=9,n=27)"},
        {30, 10,3, 8, 50000, "BOUND(k=3,r=10,n=30)"},
        // Conjecture boundary n = k*r (k=4, girth>=5)
        {16, 4, 4, 6, 15000, "BOUND(k=4,r=4,n=16)"},
        {20, 5, 4, 6, 12000, "BOUND(k=4,r=5,n=20)"},
        {24, 6, 4, 6, 10000, "BOUND(k=4,r=6,n=24)"},
        // Conjecture boundary n = k*r (k=5, girth>=6)
        {25, 5, 5, 6, 8000,  "BOUND(k=5,r=5,n=25)"},
        {30, 6, 5, 6, 6000,  "BOUND(k=5,r=6,n=30)"},
        // Conjecture boundary n = k*r (k=6, girth>=7, including OPEN r=8, n=48!)
        {30, 5, 6, 6, 5000,  "BOUND(k=6,r=5,n=30)"},
        {48, 8, 6, 6, 2500,  "OPEN_ENDPOINT(k=6,r=8,n=48)"},
    };

    printf("%-28s | %2s %2s %2s | %9s | %5s | %6s | %6s | %s\n",
           "Task", "n", "r", "k", "BestE", "Girth", "UpEarl", "UpLate", "Status");
    printf("-------------------------------------------------------------------------------------------\n");
    for (size_t i = 0; i < tasks.size(); ++i) {
        const auto &t = tasks[i];
        auto res = run_sa(t.n, t.r, t.k, t.restarts, t.steps, 20261207ULL + i * 1337ULL);
        printf("%-28s | %2d %2d %2d | %9.1f | %5d | %5.1f%% | %5.1f%% | %s\n",
               t.tag, t.n, t.r, t.k, res.best_e, res.best_girth,
               100.0 * res.uphill_rate_early, 100.0 * res.uphill_rate_late,
               res.found ? "FOUND_WITNESS!" : "no_cex");
        fflush(stdout);
    }
    return 0;
}
