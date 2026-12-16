#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <unordered_map>
#include <vector>
#include <ctime>
typedef unsigned __int128 u128;
static int n;
static std::vector<u128> comp;
struct Key {
  u128 mask;
  int iso;
  bool operator==(const Key &o) const { return mask == o.mask && iso == o.iso; }
};
struct H {
  size_t operator()(const Key &k) const {
    uint64_t a = (uint64_t)k.mask, b = (uint64_t)(k.mask >> 64);
    uint64_t h = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x7f4a7c15ULL) * 0xC2B2AE3D27D4EB4FULL;
    return h ^ ((uint64_t)k.iso * 0x517cc1b727220a95ULL);
  }
};
static std::unordered_map<Key, int, H> memo[2];

static int solve(u128 avail, int iso, int turn) {
  // Dynamically peel isolated elements in avail
  u128 m = avail;
  u128 rem = avail;
  while (rem) {
    // find lowest set bit
    int i;
    uint64_t lo = (uint64_t)rem;
    if (lo) i = __builtin_ctzll(lo);
    else i = 64 + __builtin_ctzll((uint64_t)(rem >> 64));
    u128 bit = (u128)1 << i;
    rem ^= bit;
    if ((m & comp[i]) == bit) {
      m ^= bit;
      iso++;
    }
  }
  if (!m) return iso;
  Key key{m, iso};
  auto it = memo[turn].find(key);
  if (it != memo[turn].end()) return it->second;
  int best = turn ? -1 : 10000;
  if (iso > 0) {
    int v = 1 + solve(m, iso - 1, !turn);
    if (turn) { if (v > best) best = v; } else { if (v < best) best = v; }
  }
  u128 cur = m;
  while (cur) {
    int i;
    uint64_t lo = (uint64_t)cur;
    if (lo) i = __builtin_ctzll(lo);
    else i = 64 + __builtin_ctzll((uint64_t)(cur >> 64));
    u128 bit = (u128)1 << i;
    cur ^= bit;
    int v = 1 + solve(m & ~comp[i], iso, !turn);
    if (turn) { if (v > best) best = v; } else { if (v < best) best = v; }
  }
  memo[turn][key] = best;
  return best;
}

static int pi_fn(int x) {
  int c = 0;
  for (int i = 2; i <= x; i++) {
    bool p = true;
    for (int d = 2; d * d <= i; d++) if (i % d == 0) { p = false; break; }
    c += p;
  }
  return c;
}

int main(int argc, char **argv) {
  int lo = atoi(argv[1]), hi = atoi(argv[2]);
  for (n = lo; n <= hi; n++) {
    clock_t t0 = clock();
    comp.assign(n + 1, 0);
    for (int i = 2; i <= n; i++)
      for (int j = 2; j <= n; j++)
        if (i % j == 0 || j % i == 0) comp[i] |= (u128)1 << j;
    u128 all = 0;
    for (int i = 2; i <= n; i++) all |= (u128)1 << i;
    memo[0].clear(); memo[1].clear();
    int L = solve(all, 0, 1);
    int S = solve(all, 0, 0);
    int p = pi_fn(n);
    int B3 = pi_fn(n/3) - pi_fn(n/6);
    int B5 = pi_fn(n/5) - pi_fn(n/6);
    int b71 = p + B3 / 2;
    int b82 = p + B5 / 2 - 1;
    int b82p = p + (B5 > 0 ? (B5 - 1) / 2 : 0);
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("n=%d L=%d LS=%d pi=%d B3=%d B5=%d b71=%d(%s) b82=%d/%d(%s) states=%zu time=%.3fs\n",
           n, L, S, p, B3, B5, b71, b71<=L?"OK":"FAIL", b82, b82p, (b82<=S && b82p<=S)?"OK":"FAIL",
           memo[0].size()+memo[1].size(), dt);
    fflush(stdout);
  }
}
