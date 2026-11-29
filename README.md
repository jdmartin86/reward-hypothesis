# The Reward Hypothesis

_All that we mean by goals and purposes can be well thought of as maximization of a scalar reward signal._  
— The Reward Hypothesis, due to Michael Littman and Rich Sutton

The paper, [Settling the Reward Hypothesis](https://arxiv.org/abs/2212.10420), proposes an axiomatic formalism of the claim and shows when it holds. It frames _goals_ as preference relations over interaction histories. The paper proves that whenever a goal satisfies all the axioms, an equivalent Markov reward is guaranteed to exist. 

#### Code
This repository contains Lean code of the paper's main theoretical result. It also contains Python code for computing the reward and discount functions for any goal under the paper's formalism. In particular, the repository contains:
1. A Lean 4 formalization of the Markov Reward Theorem (Theorem 4.1) ([`lean/`](lean/)). 
2. The algorithm from Bowling et al., 2023 ([`python/reward_hypothesis.py`](python/reward_hypothesis.py)).

The paper also introduces an algorithm for computing rewards and discounts. 
This algorithm returns approximate solutions within $\epsilon$ of the true rewards and discounts expressed by a preference relation over histories.

📝 Paper: [Settling the Reward Hypothesis](https://arxiv.org/abs/2212.10420).  
🎞️ Slides: [ICML Spotlight, 2023](https://icml.cc/media/icml-2023/Slides/25534_aJY3dQW.pdf).

#### Build and Run
Clone this git repo and enter the directory.
```
git clone git@github.com:jdmartin86/reward-hypothesis.git
cd reward-hypothesis
```

##### Checking the Lean Proof
With [elan](https://github.com/leanprover/elan) installed:
```
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build           # check all proofs
```
See [`lean/README.md`](lean/README.md) for more.

##### Running the Algorithm
1. Build the Docker image.
```
docker build -t rh .
```

2. Run the Docker image.
```
docker run rh
```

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
