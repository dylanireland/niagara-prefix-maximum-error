# The maximum error of a truncated Niagara rule table

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

A network switch can divide its traffic among several servers with a short table of rules. If the memory has no
room for the whole table, one can leave out the most special rules. How much worse does the split get? In 2021
Y. Sadeh, O. Rottenstreich and H. Kaplan conjectured that no server is then off by twice as much as with the best
table of the same length [1]. Blake Stone was the first to publish a proof, on 23 December 2026 [5]. The paper in this
repository, [paper.tex](paper.tex), was made public two days later and gives two proofs that were found independently.

The paper is on Hexagon: [hexagon:2612.11869](https://hexagonmath.org/2612.11869).

## The tables

The switch reads a few bits of every packet, the address. A rule consists of a prefix and a server. If several
rules fit an address, the one with the longest prefix counts.

An example with 16 addresses and three servers that should get 7, 6 and 3 of them. The algorithm Niagara of
N. Kang and others [2] starts with a rule for all addresses. Then it takes addresses, in steps of 1, 2, 4, 8 and
so on, from the server with the largest surplus and gives them to the server with the largest deficit.

| Rule | Prefix | Server | Servers of the addresses 0000 to 1111 | Largest error |
| --- | --- | --- | --- | --- |
| 1 | `****` | 1 | `1111 1111 1111 1111` | 9 |
| 2 | `0***` | 2 | `2222 2222 1111 1111` | 3 |
| 3 | `000*` | 3 | `3322 2222 1111 1111` | 1 |
| 4 | `1000` | 3 | `3322 2222 3111 1111` | 0 |

If there is room for only three rules, one leaves out the last one, and two servers are off by one address.

## The question and the answer

Is it good to keep the first n rules of Niagara, or are there much better tables with n rules? Sometimes there is a
better one. If five servers should get 4, 1, 1, 1 and 1 of 8 addresses, the first two rules of Niagara give 4
addresses to the second server, which is 3 too many. With another second rule no server is off by more than 2.

The answer: for every number n of rules and every target

    largest error of the first n rules of Niagara  <  2 * smallest possible largest error with n rules

unless both are 0. More exactly, for every power of two t Niagara needs the smallest possible number of rules to bring
all errors below t. The factor 2 cannot be improved, as an example in [1] shows.

## The idea of the proof

Fix a power of two t. One can show that steps smaller than t are not needed to bring all errors below t. Then every
server gets a multiple of t addresses, and its share is rounded up or down to one of the two multiples next to it.
There are many ways to do this, and Niagara finds one of them. The proof compares the numbers of rules that they need. It
starts with the largest power of two and goes down step by step. What makes it work is a statement about all the other
ways: if one of them rounds up r more of the servers with the largest remainders than Niagara does, it needs at least
r more rules.

The paper also has a second, shorter proof. It uses a theorem of Sadeh, Rottenstreich and Kaplan [3], which says that
the first n rules of Niagara are the best ones if one adds up the errors of all servers.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes less than a minute. The last line has to be
CONFIRMED. The program knows only the definitions. It searches through the sequences of rules in small cases, for
example for all ways to divide 16 addresses, and compares the smallest possible errors with those of Niagara.

    python3 second_check.py

This takes less than a minute, too. It shares no code with the first program and tests the steps of the proofs.

The programs only cover small cases. That the statement holds for all targets rests on the proof, which does not use
them.

## What is open

- What is the best factor for a given number k >= 3 of servers? In all cases that were computed it is at most
  2 - 2/(k-1), and the paper has examples that come as close to this as one likes.
- Is the same true if only the servers with too many addresses count? In all cases that were computed it is.

## Earlier work

- Kang, Ghobadi, Reumann, Shraer and Rexford [2] invented Niagara and proposed to leave out the most special rules.
- Sadeh, Rottenstreich, Barkan, Kanizo and Kaplan [4] proved that the complete table of Niagara is as short as possible.
- Sadeh, Rottenstreich and Kaplan [1] found an algorithm for the best table with n rules, gave the example for the factor
  2 and made the conjecture. In [3] they proved that the first n rules are optimal for the sum of all errors.

How the work was made is stated in the Acknowledgments of the paper.

1. Y. Sadeh, O. Rottenstreich and H. Kaplan, [Optimal weighted load balancing in
   TCAMs](https://arxiv.org/abs/2112.14732), *IEEE/ACM Transactions on Networking* 30 (2022), 985-998.
2. N. Kang, M. Ghobadi, J. Reumann, A. Shraer and J. Rexford, [Efficient traffic splitting on commodity
   switches](https://doi.org/10.1145/2716281.2836091), CoNEXT 2015.
3. Y. Sadeh, O. Rottenstreich and H. Kaplan, [Load balancing with minimal deviation in switch
   memories](https://doi.org/10.1109/TNSM.2023.3285749), *IEEE Transactions on Network and Service Management* 20
   (2023), 4283-4296.
4. Y. Sadeh, O. Rottenstreich, A. Barkan, Y. Kanizo and H. Kaplan, [Optimal representations of a traffic distribution in
   switch memories](https://doi.org/10.1109/TNET.2020.2977477), *IEEE/ACM Transactions on Networking* 28 (2020), 930-943.
5. B. Stone, [Dyadic maximum-deviation optimality of truncated
   Niagara](https://github.com/blakestone-x/math/tree/main/Optimization/Niagara-Dyadic-Maximum-Deviation-Optimality-0734),
   preprint, 23 December 2026.

The paper has the full list of references.

## License and citation

Programs: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
