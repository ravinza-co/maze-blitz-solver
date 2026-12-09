# maze-blitz-solver

Fastest exact shortest-path solver for the [64-Maze Blitz: Fastest Python Solver Wins](https://make.fun/bounty/u-bryanphan-64-maze-blitz-fastest-python-solver-wins-c2420142) bounty on make.fun.

![bounty](https://make.fun/badge/u-bryanphan-64-maze-blitz-fastest-python-solver-wins-c2420142.svg)
![rank](https://make.fun/badge/u-bryanphan-64-maze-blitz-fastest-python-solver-wins-c2420142/ravinza-co/maze-blitz-solver/rank.svg)
![reward](https://make.fun/badge/u-bryanphan-64-maze-blitz-fastest-python-solver-wins-c2420142/ravinza-co/maze-blitz-solver/reward.svg)

`main.py` (Python 3.13, standard library only) reads a batch of up to 64 grid mazes from `/input/<id>.in` and writes the minimum 4-directional step count from `S` to `E` (or `-1`) per maze to `/output/<id>.out`.

Approach: per-maze dispatch by bit-parallel junction density — corridor contraction + Dijkstra for serpentine mazes, padded deque BFS for perfect mazes, bidirectional bit-parallel BFS on sliding row windows for junction-dense large grids, full-grid bit-parallel BFS otherwise, with a round-limit fallback that bounds every path to deque worst-case. Verified exact against an independent reference BFS on 1,950 stress cases; deterministic (byte-identical across runs).
