# Let Functions Speak: Lightweight Parametric Polymorphism via Domain and Range Types

This is the artifact for paper *Let Functions Speak: Lightweight Parametric Polymorphism via Domain and Range Types*.

The appendix is in the extended version of the paper on [arxiv](https://arxiv.org/abs/2603.23360).

The paper introduces $F^{DR}_{<:}$, which extends System $F_{<:}$ with two projection types: `Dom F` (the domain of a function type `F`) and `Range F` (its range).
A function `f : F` can then be applied to an argument of type `Dom F`, and the result has type `Range F`, even while `F` is an abstract type variable.
The artifact is a Rocq (Coq) mechanization of the calculus and its metatheory:

* [`domrange/`](domrange): $F^{DR}_{<:}$ (paper Sections 3–6), with and without the pair extension, on both kernel and full $F_{<:}$.
  It also contains a syntactic proof of type safety for $F^{DR}_{<:}$ (paper Appendix C), the paper's examples, and an example that shows what $F^{DR}_{<:}$ adds over $F_{<:}$.
* [`hk_domrange/`](hk_domrange): the higher-kinded $F^{DR}_{\omega <:}$ (paper Appendix A).

The main result of every system is *semantic type soundness with weak normalization*, proved with a logical relation: every closed well-typed term evaluates to a value of its type.
For $F^{DR}_{<:}$, the artifact also proves type safety syntactically, by progress and preservation, together with the witness property about types.

The artifact is archived on Zenodo, https://doi.org/10.5281/zenodo.23306373, with the sources and a saved Docker image.
The Docker image is also on Docker Hub as [`pinkelf/domrange-artifact`](https://hub.docker.com/r/pinkelf/domrange-artifact).

## Getting Started (about 30 minutes)

The proofs need only **Coq** and its standard library.
We tested Coq **8.18.0** (the version in the Docker image) and **8.19.2**; later versions are likely to work but not guaranteed.
If you already have one of them installed, skip to **Build the proofs** below.

### Option A: Docker

The image `pinkelf/domrange-artifact:1.0` contains Ubuntu 22.04, OCaml 4.14.1, Coq 8.18.0, and the proofs in `/root/artifact` (not yet compiled); it is about 1 GB.
Get it in one of three ways.

Pull it from [Docker Hub](https://hub.docker.com/r/pinkelf/domrange-artifact):

```sh
docker pull pinkelf/domrange-artifact:1.0
```

Or load the saved image `domrange-artifact-image.tar.gz` from [Zenodo](https://doi.org/10.5281/zenodo.23306373):

```sh
docker load -i domrange-artifact-image.tar.gz
```

Or build it from the [`Dockerfile`](Dockerfile) in this directory; this compiles OCaml and Coq from source and takes about 5–15 minutes:

```sh
docker build -t pinkelf/domrange-artifact:1.0 .
```

Then start a shell in `/root/artifact`:

```sh
docker run -it --rm pinkelf/domrange-artifact:1.0
```

The image is built for x86-64.
On Apple Silicon, add `--platform linux/amd64` to `docker pull` and `docker run`; the image then runs under emulation, which is slower.

Inside the container, continue with **Build the proofs** below.

### Option B: Install Coq with opam

If you do not have opam, install it by following https://opam.ocaml.org/doc/Install.html.
Then:

```sh
opam switch create domrange 4.14.1
eval $(opam env --switch=domrange)
opam install coq.8.18.0
coqc -v      # The Coq Proof Assistant, version 8.18.0
```

### Build the proofs

From this directory:

```sh
make
```

The whole build takes under a minute (about 15 seconds on a laptop).
The build succeeds if `make` exits without an error.
Coq prints deprecation warnings (`intuition-auto-with-star`, `unused-pattern-matching-variable`, …) along the way; they are harmless.

`make` runs the following steps in each of the two directories, so you can also build one directory by hand:

```sh
cd domrange          # or hk_domrange
coq_makefile -f _CoqProject -o CoqMakefile
make -f CoqMakefile
```

Single files can be checked directly with `coqc`, in dependency order.
Only two files depend on another: `lowerbound_example.v` on `fsub_domrange.v`, and `examples.v` on `fsub_domrange_full.v`.

```sh
cd domrange && coqc -R . Top fsub_domrange.v && coqc -R . Top lowerbound_example.v
```

`make clean` removes all build products.

## Claims

All section, figure, lemma, and theorem numbers below refer to the paper draft submitted with this artifact, which is provided with the submission and is not part of this archive.
Sections 1–9 of the paper, with the same numbering, are also on arXiv: https://arxiv.org/abs/2603.23360 (version 2).
Appendix A, the higher-kinded system, is only in the extended version.
Appendix C, the syntactic proof, and its numbers refer to the extended version.
Notably, the correspondence may be subject to change, as the paper is not the final version yet.

### Theorems

| Paper claim    | Description                       | Coq name                                         |
| -------------- | --------------------------------- | ------------------------------------------------ |
| Lemma 5.1      | Semantic weakening                | `valt_weaken`                                  |
| Lemma 5.2      | Semantic substitution             | `valt_subst`                                   |
| Lemma 5.3      | Semantic functionality            | `valt_functionally`                            |
| Lemma 5.4      | Semantic subtyping                | `vstp_stp`                                     |
| Theorem 5.5    | Fundamental theorem of subtyping  | `stp_fundamental`                              |
| Theorem 5.6    | Fundamental theorem               | `fundamental`                                  |
| Corollary 5.7  | Safety                            | `safety`                                       |
| Lemma 6.1      | Semantic well-formed pairs        | `valt_pairly`                                  |
| Lemma 6.2      | Semantic typing of fst projection | `sem_fst`                                      |
| Lemma A.1      | Kind uniqueness                   | `hk_unique'`                                   |
| Lemma A.2      | Kinding proof uniqueness          | `hk_unique`                                    |
| Lemma A.3      | Kinding of type substitution      | `hask_subst`, `has_kind_subst_inverse`       |
| Lemma A.4      | Equivalence preserves kinding     | `eq_type_preserve_kind`                        |
| Lemma A.5      | Subtyping preserves kinding       | `stp_preserve_kind`                            |
| Lemma A.6      | Functionality                     | `valt_functionality`                           |
| Lemma A.7      | Semantic weakening                | `valt_weaken`                                  |
| Lemma A.8      | Semantic substitution             | `valt_subst`                                   |
| Lemma A.9      | Proof irrelevance                 | `val_type_irrel`                               |
| Theorem A.10   | Fundamental of equivalence        | `val_type_equiv`                               |
| Theorem A.11   | Fundamental of subtyping          | `vstp_stp`                                     |
| Theorem A.12   | Fundamental                       | `fundamental`                                  |
| Corollary A.13 | Safety                            | `safety`                                       |
| Lemma C.1      | Arrow inversion by projection     | `stp_fun_dom`, `stp_fun_range_r`             |
| Lemma C.2      | Soundness of shapes               | `stp_qshape`                                   |
| Corollary C.3  | Quantifier inversion              | `stp_inv_all`                                  |
| Lemma C.4      | Canonical forms                   | `canonical`                                    |
| Lemma C.5      | Witness property on shapes        | `witness_shape`, `canonical_app_fun`         |
| Theorem C.6    | Preservation                      | `preservation`                                 |
| Theorem C.7    | Progress                          | `progress`                                     |
| Corollary C.8  | Type safety                       | `type_safety`                                  |
| Lemma C.9      | Normal forms                      | `nf_equiv`, `nf_normal`, `stuck_shape`     |
| Theorem C.10   | Witness property                  | `witness_cases`, `witness`, `witness_call` |

### Examples

| Paper claim     | Description                                                             | Coq name                                          |
| --------------- | ----------------------------------------------------------------------- | ------------------------------------------------- |
| Sections 1, 2.4 | *eta* at `∀F <: Top. F → Dom(F) → Range(F)`, and its application | `etaHasTypeAny`, `etaWithArgHasTypeAny`       |
| Section 3.1     | `map` over Church lists, with one type parameter and with two         | `dmapHasType`, `smapHasType`                  |
| Section 3.2     | *etaErr* is well typed                                                | `etaErrHasType`                                 |
| Section 6.2     | `mapFst`, `mapFst1`, `mapFst2`                                    | `map1HasType`, `map3HasType`, `map2HasType` |

### Additional results

`domrange/lowerbound_example.v` also shows what $F^{DR}_{<:}$ adds over $F_{<:}$, a point the final version of the paper will discuss in Section 3.
The term

```
  g := ΛF <: Bool → Bool. λf:F. λh:Range(F) → Dom(F). f (h (f true))
```

type-checks (`gHasType`) and is used at two instantiations, `Bool → Bool` and `Top → Bool` (`client1HasType`, `client2HasType`).
In $F_{<:}$, no closed type is below a type variable (`fsub_no_lower_bound`, `fsub_bool_not_below_var`), so expanding `F <: Bool → Bool` into `A → B` leaves the goal `Bool <: A` underivable, whereas `Bool <: Dom(F)` is derivable (`domrange_bool_below_dom`).
The gap therefore needs a bounded function variable.
`nestHasType` types a nested projection `Dom(Dom(G))` used as a function.

## Axiom Check (Evaluation)

**1. Check that every proof is complete.**
`make` succeeds, and no proof is admitted:

```sh
grep -n -w -E 'Admitted|admit|Axiom|Parameter|Hypothesis|Conjecture' domrange/*.v hk_domrange/*.v   # no output
```

**2. Check the axioms.**
The last file in each directory, `Assumptions.v`, runs `Print Assumptions` on every headline result while `make` compiles it.
The expected output is:

* for `fundamental` and `safety` in each `domrange/fsub_domrange*.v`: functional extensionality (`functional_extensionality_dep`) and propositional extensionality (`propositional_extensionality`);
* for the five lemmas of `domrange/examples.v`, the six of `domrange/lowerbound_example.v`, and the six of `domrange/f_sub_domrange_syntactic.v`: `Closed under the global context` (no axioms);
* for `fundamental` and `safety` in `hk_domrange/fosubdr.v`: the same two extensionality axioms, plus `Eqdep.Eq_rect_eq.eq_rect_eq`, which comes from the `dependent destruction` tactic.

All three axioms are consistent with Coq's logic and come from its standard library.

**Axiom Explanation**: We informally claim that functional and propositional extensionality are not necessary; we use them to keep the artifact simple.

- To drop them, state the rewriting lemmas (`valt_weaken'`, `valt_subst_gen'`) as bi-implications (`<->`) instead of equalities, and use each of them in both directions.
- The reason is that a semantic interpretation is a function into `Prop`, so an equality between two interpretations needs extensionality.
- The higher-kinded development uses the `dependent destruction` tactic (hence `eq_rect_eq`), because `inversion` handles its heterogeneous equalities poorly.

## Paper-to-Artifact Correspondence

Each development is a single file, so we list the common names here.

### $F^{DR}_{<:}$ (Sections 4–5): `domrange/fsub_domrange.v`, `domrange/fsub_domrange_full.v`

Figures 1–3 are Section 4; Figures 4–8 are Section 5.

| Paper                                              | Coq                                                               |
| -------------------------------------------------- | ----------------------------------------------------------------- |
| Syntax (Fig. 1)                                    | `ty`(type), `tm`(term)                                        |
| Subtyping (Fig. 2)                                 | `stp`                                                           |
| Typing (Fig. 3)                                    | `has_type`                                                      |
| Values, selection paths (Fig. 4)                   | `vl`, `sel`, `vtype`                                        |
| Big-step reduction (Fig. 5)                        | `teval`, `tevaln`                                             |
| Path positivity,`<:_s` (Fig. 6)                  | `pos`, `vstp`(semantic subtyping)                             |
| Value interpretation`V⟦T⟧_s` (Fig. 6)          | `val_type` (with `vt_fun`, `vt_dom`, `vt_range` subcases) |
| Well-formed functionality`LF(V)` (Fig. 7)        | `likeFunctionType`                                              |
| Environment and expression interpretation (Fig. 7) | `env_type`, `exp_type`                                        |
| Semantic subtyping and typing (Fig. 8)             | `sem_stp`, `sem_type`                                         |

The typing rules are named as in the paper: `t-app-dr` is `t_app_dom_range`; `s-top` and `s-bot` are `s_any` and `s_nothing`; `s-var` is `s_tvar`.

### Pairs (Section 6): `domrange/fsub_domrange_pair.v`, `domrange/fsub_domrange_full.v`

Fig. 9 is Section 6.1; Figs. 10–11 are Section 6.4.

| Paper                                                  | Coq                                                                                                                                 |
| ------------------------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------- |
| Syntax, subtyping, and typing extensions (Fig. 9)      | `TPair`, `TFst`, `TSnd`; `s_pair`, `s_fst_*`, `s_snd_*`; `t_pair`, `t_fst_std`, `t_fst`, `t_snd_std`, `t_snd` |
| Pair values, selectors, reduction,`LP(V)` (Fig. 10)  | `vpair`, `sel`, `teval`, `likePair`                                                                                         |
| Updated value and environment interpretation (Fig. 11) | `val_type`, `env_type`                                                                                                          |

### $F^{DR}_{\omega <:}$ (Appendix A): `hk_domrange/fosubdr.v`

Figs. 12–16 are Appendix A.1; Figs. 17–21 are Appendix A.2.

| Paper                                                         | Coq                                                                            |
| ------------------------------------------------------------- | ------------------------------------------------------------------------------ |
| Syntax (Fig. 12)                                              | `kn`(kind), `ty`, `tm`, `TopK`(Top[K])                                 |
| Kinding (Fig. 13)                                             | `has_kind`                                                                   |
| Type equivalence (Fig. 14)                                    | `eq_type`                                                                    |
| Subtyping (Fig. 15)                                           | `stp`                                                                        |
| Typing (Fig. 16)                                              | `has_type`                                                                   |
| Well-formed contexts                                          | `WfΔ`                                                                       |
| Value types of kind`K`, selection paths (Fig. 17)           | `val_kind`, `tpe`, `sel`                                                 |
| Path positivity, semantic equivalence and subtyping (Fig. 18) | `pols`, `veq`, `vstp`                                                    |
| Value interpretation of a kinding derivation (Fig. 19)        | `val_type`                                                                   |
| Environment interpretation and invariants (Fig. 20)           | `env_kv`, `env_type`, `env_dt`, `env_func`, `likeFunc`, `exp_type` |
| Semantic typing (Fig. 21)                                     | `sem_type`                                                                   |

### Syntactic proof (Appendix C): `domrange/f_sub_domrange_syntactic.v`

Figs. 22–24 are Appendix C.

| Paper                                                    | Coq                                                 |
| -------------------------------------------------------- | --------------------------------------------------- |
| Syntax, subtyping, and typing (Figs. 1–3)               | `ty`, `tm`, `stp`, `has_type`               |
| Values and small-step reduction (Fig. 22)                | `value`, `step`, `multistep`                  |
| Shapes, shape of a type, projections of shapes (Fig. 23) | `qsh`, `qshape`, `qdom`, `qrange`           |
| Order on shapes, canonical forms (Fig. 23)               | `qsub`, `canon`                                 |
| Normal forms, stuck and normal types (Fig. 24)           | `nf`, `ndom`, `nrange`, `stuck`, `normal` |

## Differences Between the Paper and the Mechanization

* **Kernel and full $F_{<:}$.**
  The paper presents full $F_{<:}$: `s-all` may shrink the bound, and `t-tapp` has no subtyping premise.
  `fsub_domrange_full.v` is exactly that system, with pairs included.
  `fsub_domrange.v` and `fsub_domrange_pair.v` use kernel $F_{<:}$ (`s_all` with equal bounds) and therefore keep the standard premise `stp J T1 U` in `t_tapp`.
  Apart from these two rules and the proof cases that use them, `fsub_domrange_full.v` is identical to `fsub_domrange_pair.v`.
  `f_sub_domrange_syntactic.v` is full $F_{<:}$ without pairs.
* **Contexts.**
  The paper's `Γ` mixes term and type variables.
  The mechanization keeps term variables (`env`, or `V` in the syntactic proof) and type variables with their bounds (`J`, or `G`) in separate contexts, an equivalent presentation (Section 4.1).
  $F^{DR}_{\omega <:}$ splits contexts three ways, as in Appendix A.1.
  In the Coq code, `JT` holds the bounds of type variables and `JK` their kinds.
* **Variables** are de Bruijn levels; bound type variables are substituted with `subst` and shifted with `splice`.
  The syntactic proof is locally nameless: free variables are levels, bound ones indices, and binders are opened with `open_ty'` and `open_tm'`.
* **Binder annotations.**
  The paper annotates binders ($\lambda x{:}T.\,t$ and $\Lambda X <: U.\,t$), while the mechanized terms carry no annotations (`tabs t`, `ttabs t`), so `t_abs` and `t_tabs` choose the parameter type and the bound.
* **Extra typing rules.**
  The rules the paper draws in gray as derivable are primitive in the semantic proofs: `t_app` (Fig. 3, derived from `t-app-dr`) and `t_fst_std`, `t_snd_std` (Fig. 9, derived from `t-fst`, `t-snd`).
  In `domrange/`, `t_stp_dom` and `t_stp_range` are typing-level forms of `s-dom-intro` and `s-range-elim`.
  Since soundness is proved semantically, these rules can be removed together with their cases in the proof of `fundamental`.
  The syntactic proof has none of them as rules and derives `t_app`, `t_stp_dom`, `t_stp_range`, and type instantiation below the bound (`t_tapp_sub`).
* **Base type.**
  Booleans (`TBool`, `ttrue`, `tfalse`) are the only base type (`t-cst`), so the paper's examples at `Int` are mechanized at `Bool`, e.g., *etaErr* is `eta [Bool] true`.
* **Evaluation** is a fuel-indexed big-step interpreter `teval n`; `tevaln H t v` states that `t` evaluates to `v` with enough fuel, which is how weak normalization is stated.
  The syntactic proof uses the small-step relation `step` instead (Fig. 22).
* **Top and Bot** are `TAny` and `TBot` in `domrange/fsub_domrange*.v`, and `TTop` and `TBot` in `domrange/f_sub_domrange_syntactic.v` and `hk_domrange/`.

## Reusability

Each development (`fsub_domrange*.v`, `f_sub_domrange_syntactic.v`, `fosubdr.v`) is self-contained apart from the Coq standard library, so it can be copied out and extended on its own.
The path-selection logical relation (`sel`, `pos`, `val_type`, `likeFunctionType`) is the reusable part.
Section 6 and `fsub_domrange_pair.v` show the recipe for a new projection family: add selectors and a well-formedness invariant (`likePair`), and the existing proofs carry over with new cases.
In the syntactic proof, the shape approximation (`qshape`, `qsub`, `stp_qshape`) inverts a subtyping relation that keeps transitivity as a rule, without transitivity elimination.

## License

This artifact is licensed under the [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
