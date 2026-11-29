# Computing Rewards and Discounts from Preferences

[`rh.py`](rh.py) computes a reward function $r$ and a discount function $\gamma$ from a preference relation over interaction histories. The relation's utilities then satisfy

$$u(t_1, t_2, \ldots, t_n) = r(t_1) + \gamma(t_1)\, u(t_2, \ldots, t_n).$$

Here $T$ is the set of transitions and $e$ is the empty history, with $r(e) = 0$ and $\gamma(e) = 1$.

## Algorithm

The algorithm queries the preference relation on only $O(|T|)$ histories: each one-step history $t$ (including $e$) and each repeated two-step history $t,t$.

1. **Sort.** Order the histories from least to most preferred (`pref_sort`). Call the least preferred history $h_-$ and the most preferred $h_+$.
2. **Scale.** For each history $h$, find the probability $p(h)$ at which the person is indifferent between $h$ and a lottery that gives $h_-$ with probability $p(h)$ and $h_+$ otherwise (`pref_scale`). Then $1 - p(h)$ is a utility that puts $h_-$ at 0 and $h_+$ at 1.
3. **Anchor.** Shift the utilities so the empty history has utility 0:
   $u(h) = (1 - p(h)) - (1 - p(e))$.
4. **Read off rewards.** For each one-step history, $r(t) = u(t)$.
5. **Read off discounts.** Since $u(t,t) = r(t) + \gamma(t)\, r(t)$, the discount is
   $\gamma(t) = \dfrac{u(t,t) - u(t)}{u(t)}$ (`get_gammas`).

The recovered $r$ and $\gamma$ match the true functions up to a positive scale factor. `main()` tests this on 100 randomly generated reward and discount functions. Each one gets a random number of transitions, and the test checks that both pairs of functions give the same normalized utilities on every history of length two or less.

## History

John D. Martin wrote the original algorithm, Algorithm 1 in the first version of [Settling the Reward Hypothesis](https://arxiv.org/abs/2212.10420). It queried preferences over all histories in $T \times T$. Niko Yasui later contributed a more efficient version that needs only the $O(|T|)$ histories above. That version is the one implemented here and in the current version of the paper.

## Run

The script uses only the Python standard library:

```
python python/rh.py
```

To run it with Docker instead, see the [main README](../README.md#build-and-run).
