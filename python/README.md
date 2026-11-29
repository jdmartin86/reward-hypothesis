# Computing Rewards and Discounts from Preferences

[`rh.py`](rh.py) computes a reward function $r$ and a discount function $\gamma$ from a preference relation over interaction histories. 

## Algorithm

The algorithm queries the preference relation on only $O(|T|)$ histories: each one-step history $t$ (including $\varepsilon$) and two-step histories $(t,t')$.

1. **Sort.** (`pref_sort`) Order the one-step histories from least to most preferred. Call the least preferred $t_-$ and the most preferred $t_+$.
2. **Scale.** (`pref_scale`) Find the scale factors $p(t)$ at which each one-step history is indifferent to the mixture $p(t) t_- + (1-p(t))t_+$. We use a binary line search that stops once successive estimates differ by less than a given tolerance parameter.
3. **Anchor.** Shift the utilities so the empty history has utility 0:
   $u(t) = (1 - p(t)) - (1 - p(\varepsilon))$.
4. **Assign rewards.** For each transition $t$, $r(t) = u(t)$.
5. **Assign discounts.** (`get_gammas`) Since $u(t,t') = r(t) + \gamma(t) u(t')$, the discount is
   $\gamma(t) = \dfrac{u(t,t') - r(t)}{u(t')}$.

The recovered $r$ and $\gamma$ match the true functions up to a positive scale factor. `main()` tests this on 100 randomly generated reward and discount functions. Each one gets a random number of transitions, and the test checks that both pairs of functions give the same normalized utilities on every history of length two or less.

## Attribution

John D. Martin wrote the original algorithm, Algorithm 1 in the first version of [Settling the Reward Hypothesis](https://arxiv.org/abs/2212.10420). It queried preferences over all histories in $T \times T$. Niko Yasui later contributed a more efficient version that needs only the $O(|T|)$ histories above. That version is the one implemented here and in the current version of the paper.

## Run

The script uses only the Python standard library:

```
python python/rh.py
```

To run it with Docker instead, see the [main README](../README.md#build-and-run).
