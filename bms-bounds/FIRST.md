# [One block of comprehension suffices for the first reflection level](FIRST.zh-CN.md)

The [forest proof](FORESTS.md) needs `FixedReflection n` for the lower bound $\beta_{n+1}\le p_n$. At $n=1$ the following direct construction replaces the [higher-level construction](Ramified.lean). It applies to every Henkin model $M$ of $T_1$, including those with nonstandard natural numbers. A *present* real is a subset of its number sort represented by an element of its set sort. All numerical variables below range over the number sort of $M$.

## Goal

Given present $X,Y$, find a present table $U$ whose columns contain $X,Y$ and are [saturated](Ramified/Saturation.lean) for the first-level requests. More precisely, for columns $x,y$ and any number $b$, if there is a present $w$ satisfying $\mathrm{Task}(X,1,x,y,b,w)$, some column must do so. These requests include pairing, projection, witnesses for the universal arithmetic program, and the positive parts of the tests. At level one there is no lower test to exclude. The request is [arithmetic](Ramified/Appeals.lean). Compile it once into a standard finite program $a$, with the two inputs and one output packaged into one real.

## Scheduling the requests

A candidate $R$ supplies one switch and one real $E_j$ for each number $j$. Its output $W_j$ is the first projection of $E_j$. Demand $W_0=X$, $W_1=Y$. Give the request $(i,k,b)$ the position

$$
j=2+\langle i,\langle k,b\rangle\rangle .
$$

Here and below, $2+$ denotes two successors. Pairing is injective and dominates both coordinates, so $i,k<j$. If switch $j$ is on, the other projections of $E_j$ must be $W_i,W_k$ and the program at $b$ must succeed on $E_j$. This gives an arithmetic validity test. A candidate with all switches off is easy to construct.

We observe the candidate using numerical digits. At $\langle j,j\rangle$ the digit is zero exactly when switch $j$ is on. At $\langle u+1,u+2\rangle$ for $u=\langle j,k\rangle$, a digit records bit $k$ of $E_j$ and the [sample](Ramified/Samples.lean) for the same program at $k$. A sample may record witnesses at internal existential gates. Each observation permits some digit. The two schedules are disjoint, the switch times are strictly increasing, and every data observation of a column follows its switch. [Schedule and program](Ramified/First/Agenda.lean)

## Choosing a stream without a second block

Call $(r,c)$ feasible if some present valid $R$ and some present graph of a path realize $r$ successive digits starting with code $c_0=0$, ending with $c_r=c$, and obeying

$$
c_{i+1}=\langle c_i,d_i\rangle \qquad (i<r).
$$

The graph records a unique code at each relevant index. Its conditions and the tests on the digits are arithmetic. Two initial existential set quantifiers form a single block. By $\Sigma^1_1$ comprehension, obtained by complementation, there is a [present table of feasible pairs](Ramified/First/Lookup.lean).

Next take the least $d$ for which $(i+1,\langle c_i,d\rangle)$ is in the table. This new rule is arithmetic relative to the table. Existence of a path of length $r$ following the rule and ending at a feasible pair is $\Sigma^1_1$. Induction follows by comprehension and set induction. To extend the path, a realization of the last pair supplies at least one possible next digit. Arithmetic least-number search gives a least one.

Two paths obeying the least-choice rule agree on their overlap by arithmetic induction. Independently, any two paths with the same length and last code agree throughout. A disagreement would propagate to the last index by injectivity of pairing, also by arithmetic induction. Thus even for a nonstandard $r$ we can pass from the last code to the entire prefix. Comprehension of the digits occurring at the ends of such least-choice paths produces a present stream $s$. Every prefix is realized by a present valid candidate. No such candidate agreeing with the earlier digits admits a smaller digit at the next index. [Paths](Ramified/First/Path.lean) · [Least digits](Ramified/First/Greedy.lean) · [Stream](Ramified/First/Stream.lean)

## Passing to a saturated table

Decode a present $R$ from the switches and bits specified by $s$. A property holds *nearby* when it holds for all present valid realizations of some prefix of $s$. Two such properties hold together nearby since one length can bound both. Every neighborhood is inhabited. Individual switches and bits agree with $R$ nearby.

For each column and each program gate, the stream also specifies the observations needed for [arithmetic convergence](Ramified/Stability.lean). At an existential gate, a witness at the decoded input persists nearby by induction on subprograms. The fixed sample then supplies the same coded witness nearby, so it works at the decoded input too. Conversely, a positive answer nearby must use the recorded witness. This proves stability of all program values and correctness of the samples at the decoded input. Equalities of projected reals are transferred one bit at a time. Consequently $R$ is valid and realizes every digit. [Neighborhoods](Ramified/First/Near.lean) · [Limit](Ramified/First/Limit.lean)

Suppose a task at $j$ is solvable for $W_i,W_k$. Put a solution with these inputs into $E_j$, turn on its switch and turn off all later switches. Earlier requests still hold since their inputs have strictly smaller indices. All observations before the switch time of $j$ are unchanged. This modified present candidate allows digit zero at that time. Minimality forces the original switch on, so $W_j$ already solves the task. The outputs therefore give the required table. [Modification](Ramified/First/Update.lean) · [Saturation](Ramified/First/Saturation.lean)

By [`goodCode`](Ramified/Witnesses.lean) the table is eligible and correct for the required tests on its parameters. Repeat for any externally fixed finite number of stages, taking the previous table as the new $Y$. The fixed-length chain gives [`first_fixedReflection`](Ramified/First.lean). The [main theorem](Forest.lean) now includes $p_1=\beta_2$ without using an identification of either side with any other ordinal.

~~~lean
import Forest
open BMSBounds
#print axioms first_fixedReflection
#print axioms pi11_eq_two_rows
~~~
