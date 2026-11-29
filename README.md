# The Reward Hypothesis
The Reward Hypothesis claims that   
_All that we mean by goals and purposes can be well thought of as maximization of a scalar reward signal._  
This idea is due to Michael Littman and Rich Sutton.

This repository contains code for computing reward and discount functions that respect the preconditions of the Reward Hypothesis. It also contains Lean code of the paper's main theoretical result. In particular, the repository contains:
1. The approximate algorithm from Bowling et al., 2023 ([`python/reward_hypothesis.py`](python/reward_hypothesis.py)).
2. An exact algorithm ([`python/exact_reward_hypothesis.py`](python/exact_reward_hypothesis.py)).
3. A Lean 4 formalization of the Markov Reward Theorem (Theorem 4.1) ([`lean/`](lean/)). 

#### Summary

The 2023 ICML paper, [Settling the Reward Hypothesis](https://arxiv.org/abs/2212.10420), proposes an axiomatic formalism of the hypothesis and proves when it holds.
The paper also introduces an algorithm for computing rewards and discounts. 
This algorithm returns approximate solutions within $\epsilon$ of the true rewards and discounts expressed by a preference relation over histories.
In the repository, we also provide an exact algorithm that is theoretically guaranteed to produce a reinforcable representation of the goal.

📝 Paper: [Settling the Reward Hypothesis](https://arxiv.org/abs/2212.10420).  
🎞️ Slides: [Spotlight presentation](https://icml.cc/media/icml-2023/Slides/25534_aJY3dQW.pdf).

#### Build and Run
1. Clone this git repo and enter the directory.
```
git clone git@github.com:jdmartin86/reward-hypothesis.git
cd reward-hypothesis
```

2. Build the Docker image.
```
docker build -t rh .
```

3. Run the Docker image.
```
docker run rh
```

#### Checking the Lean Proof
With [elan](https://github.com/leanprover/elan) installed:
```
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build           # check all proofs
```
See [`lean/README.md`](lean/README.md) for more.

#### Citation
To cite this paper use the following
```
@inproceedings{bowling2023settling,
  title={Settling the Reward Hypothesis},
  author={Bowling, Michael and Martin, John D and Abel, David and Dabney, Will},
  booktitle={International Conference on Machine Learning},
  pages={3003--3020},
  year={2023},
  organization={PMLR}
}
```
