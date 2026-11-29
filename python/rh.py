"""Recovers reward and discount functions from preferences over histories.

1. Randomly generates reward and discount functions.
2. Uses them to answer preference queries over one-step and repeated two-step
   histories: order information (pref_sort) and scale information (pref_scale).
3. Reconstructs the rewards and discounts from those preferences
   (get_reward_and_gamma).
4. Checks that the reconstructed functions induce the same normalized
   utilities as the true ones.

See README.md in this directory for a description of the algorithm.
"""
import random
from functools import partial
from itertools import product


"""
Utilities
"""
def utility(reward, gamma, hist):
    def helper(ts):
        t, *ts = ts
        if len(ts) == 0:
            return reward[t]
        return reward[t] + gamma[t] * helper(ts)

    ts = hist.split(',')
    return helper(ts)


def minmax(dictionary):
    k, v = next(iter(dictionary.items()))
    best = {'k': k, 'v': v}
    worst = {'k': k, 'v': v}

    for k, v in dictionary.items():
        if v > best['v']:
            best = {'k': k, 'v': v}
        if v < worst['v']:
            worst = {'k': k, 'v': v}

    return worst, best


def get_two_step_hists(t_list):
    up_to_two_step = [','.join(ts) for ts in product(t_list, t_list)]
    return [h for h in up_to_two_step if 'e' not in h]


def normalize(util):
    worst, best = minmax(util)
    denom = best['v'] if best['v'] > 0 else abs(worst['v'])
    return {k: v / denom for k, v in util.items()}


"""
Subroutines
"""
def pref_sort(true_utils):
    return [k for k, v in sorted(true_utils.items(), key=lambda item: item[1])]


def pref_scale(hist_list, true_utils):
    low = true_utils[hist_list[0]]
    high = true_utils[hist_list[-1]]
    return {k: (v - high) / (low - high) for k, v in true_utils.items()}


def get_gammas(utils):
    """Uses two-step histories of the form 't,t'."""
    t_list = [k for k in utils if len(k.split(',')) == 1 and k != 'e']
    gamma = {k: (utils[f"{k},{k}"] - utils[k]) / utils[k] for k in t_list}
    gamma['e'] = 1
    return gamma


"""
Algorithm
"""
def get_reward_and_gamma(reward, gamma, t_list):
    """Computes reward and discount functions from preferences.

    Only queries O(|T|) histories: each one-step history 't' and each
    repeated two-step history 't,t'.
    """
    # one-step histories (including 'e') and repeated two-step histories
    twos = [h for h in get_two_step_hists(t_list) if h.split(',')[0] == h.split(',')[1]]
    hists = twos + t_list

    # get preferences
    true_utils = {t: utility(reward, gamma, t) for t in hists}

    # sort, prefscale
    sorted_hists = pref_sort(true_utils)
    p = pref_scale(sorted_hists, true_utils)

    # assign utility, shifted so the empty history 'e' has utility 0
    invp = {k: 1 - p[k] for k in sorted_hists}
    util = {k: v - invp['e'] for k, v in invp.items()}

    # output
    r = {k: v for k, v in util.items() if len(k.split(',')) == 1}
    g = get_gammas(util)
    return r, g


"""
Experiments
"""
def evaluate(true_r, true_g, alg_r, alg_g, eps=1e-6):
    # define utility functions
    true_util = partial(utility, true_r, true_g)
    alg_util = partial(utility, alg_r, alg_g)

    # get histories
    t_list = list(true_r.keys())
    hists = get_two_step_hists(t_list) + t_list

    # make utility dictionaries
    utils_t = {h: true_util(h) for h in hists}
    utils_a = {h: alg_util(h) for h in hists}

    # normalize
    norm_t = normalize(utils_t)
    norm_a = normalize(utils_a)

    # output
    res = {}
    for k, v in norm_t.items():
        res[k] = {'true': v,
                  'algo': norm_a[k],
                  'close': v - eps < norm_a[k] < v + eps}

    return res


def get_random_value_function(min_t, max_t):
    num_transitions = random.randint(min_t, max_t)

    reward = {f'{i}': random.uniform(-10, 10) for i in range(num_transitions)}
    reward['e'] = 0

    gamma = {f'{i}': random.random() for i in range(num_transitions)}
    gamma['e'] = 1

    return reward, gamma


def main():
    num_trials = 100
    min_t, max_t = 3, 100
    successes = 0

    for _ in range(num_trials):
        reward, gamma = get_random_value_function(min_t, max_t)
        t_list = list(reward.keys())

        alg_r, alg_g = get_reward_and_gamma(reward, gamma, t_list)
        res = evaluate(reward, gamma, alg_r, alg_g)

        if not all(v['close'] for v in res.values()):
            for k in res:
                print(f'{k}:')
                for j in res[k]:
                    print(f'\t{j}\t=\t{res[k][j]}')
            print('\n\n')
            raise AssertionError('Recovered utilities do not match the true utilities.')

        successes += 1

    print(f'get_reward_and_gamma: {successes}/{num_trials}')


if __name__ == '__main__':
    main()
