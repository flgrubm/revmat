---

title: A fixture of every feature, with $\mathsf{WKL}_0$
summary: Exercises quoted declarations, links into the API docs, citations, maths and every figure; "quotes" too.
order: 99
---

Reverse mathematics in $\mathsf{RCA}_0$, $\Pi^1_1\text{-}\mathsf{CA}_0$ and $\Sigma^0_1$, with
the set $X$. Over $\mathsf{RCA}_0$, König's lemma is equivalent to arithmetical comprehension
([Simpson2009], Theorem III.7.2); see [the theorem](lean:ReverseMath.RCA₀.kl_iff_aca), the
module [`Principles.KL`](lean:ReverseMath.Principles.KL) and Foundation's
[sequences](lean:FFL.FirstOrder.Arithmetic.Seq). Inline names link by themselves:
`RCA₀.kl_iff_aca`, `Model.Definable`, `ReverseMath.ACA₀`, and again `RCA₀.kl_iff_aca`; `lake
build` does not. A page of [the guide](/guide/systems/) and "a quotation"...

$$
\mathsf{RCA}_0 \vdash \mathsf{KL} \leftrightarrow \mathsf{ACA}_0
\qquad
\forall X \, \exists Y \, \forall n \, (n \in Y \leftrightarrow \varphi(n, X))
$$

## A quoted declaration

```lean decl=ReverseMath.RCA₀.kl_iff_aca
```

## Its statement

```lean decl=ReverseMath.RCA₀.setOf_mem statement
```

## Plain code

```lean
example : KL 𝔐 ↔ ACA 𝔐 := RCA₀.kl_iff_aca
```

| system           | sets                  |
| ---------------- | --------------------- |
| $\mathsf{RCA}_0$ | the computable sets   |
| $\mathsf{ACA}_0$ | the arithmetical sets |

## The figures

```figure systems
```

```figure layers
```

```figure pipeline
```

```figure bridge
```
