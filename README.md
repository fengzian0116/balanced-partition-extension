# Extending Balanced Partitions in Uniform Hypergraphs under Local Cover and Compression Hypotheses

## 局部覆盖与压缩条件下均匀超图的等分扩张

**Zian Feng**  
Department of Cardiology, The First Affiliated Hospital of USTC, Division of Life Sciences and Medicine, University of Science and Technology of China, Hefei, Anhui, China.

[English and Chinese PDF · 中英双语论文](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](Proof.lean)

### Result

A conditional extension theorem for complementary halves of a balanced core in a uniform hypergraph.

### 结论

在均匀超图的局部覆盖、稀疏与压缩条件下，证明核心中两个互补半集可以共同扩张。

## Formal proof · 形式化证明

The entry point is `main_result` in [Proof.lean](Proof.lean). The file ends with an axiom audit. The toolchain is Lean 4.36.0 and the dependency is [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

在仓库根目录执行下列命令。最后一行会检查定理，并列出形式化证明所依赖的公理。

```sh
lake update
lake exe cache get
lake env lean Proof.lean
```

## Typesetting · 论文排版

[English source](english.tex) · [中文正文](chinese.tex) · [Title metadata · 题名](metadata.tex)

Build the bilingual PDF with Tectonic, or run XeLaTeX twice with the Fandol and TeX Gyre fonts installed. Both language versions appear in one file, with links in the running headers.

使用 Tectonic 编译，或在安装 Fandol 和 TeX Gyre 字体的环境中运行两次 XeLaTeX。点击页眉可以在中英文之间切换。

```sh
tectonic -X compile paper.tex
```

## Citation · 引用

Zian Feng. *Extending Balanced Partitions in Uniform Hypergraphs under Local Cover and Compression Hypotheses*. Research note, December 2026. https://github.com/fengzian0116/balanced-partition-extension
