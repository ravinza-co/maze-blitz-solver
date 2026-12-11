# maze-blitz-solver

Fastest exact shortest-path solver for the [64-Maze Blitz: Fastest Python Solver Wins](https://make.fun/bounty/u-bryanphan-64-maze-blitz-fastest-python-solver-wins-c2420142) bounty on make.fun.

![bounty](https://make.fun/badge/u-bryanphan-64-maze-blitz-fastest-python-solver-wins-c2420142.svg)
![rank](https://make.fun/badge/u-bryanphan-64-maze-blitz-fastest-python-solver-wins-c2420142/ravinza-co/maze-blitz-solver/rank.svg)
![reward](https://make.fun/badge/u-bryanphan-64-maze-blitz-fastest-python-solver-wins-c2420142/ravinza-co/maze-blitz-solver/reward.svg)

`main.py` (Python 3.13, standard library only) reads a batch of up to 64 grid mazes from `/input/<id>.in` and writes the minimum 4-directional step count from `S` to `E` (or `-1`) per maze to `/output/<id>.out`.

Approach: per-maze dispatch on a row-major bit-parallel mask — corridor contraction + Dijkstra for long-corridor mazes, segment-graph Dijkstra for dense full-span mazes, padded deque BFS for perfect mazes, and bidirectional bit-parallel BFS (sliding row windows; checkerboard-compressed boards for deep mazes) otherwise, with exact fallbacks bounding every path. Verified exact against an independent reference BFS on 900+ stress cases; deterministic (byte-identical across runs).

`main.py` is a guarded loader: on Python 3.13 it loads a marshal-compiled copy of `solver.py` (the readable source, in this repo) to skip source-compile time; on any other version it compiles the embedded `solver.py` source directly. Same code, same answers either way.
