import marimo

__generated_with = "0.25.1"
app = marimo.App(width="medium")


@app.cell
def _():
    """
    Exercício 1 - Exclusão mútua num anel com testemunho (SFOTS proposicional em Z3)

    Correr com:  python AnelTestemunha.py
    Requer:      pip install z3-solver
    """
    import time
    from z3 import (Bool, And, Or, Not, Implies, Solver, sat, unsat, PbEq,
                    SolverFor, Function, BoolSort, ForAll, substitute, simplify,
                    is_app, BoolVal)
    import z3
    import G23.pdr_lia as pdr_lia
    import G23.cap4_1_interpolantes_invariantes as itpmod
    import marimo as mo




    # ---------------------------------------------------------------------------
    # ALÍNEA 1 - O SFOTS: variáveis, I (inicial), T (transição), E (erro)
    # Um "estado" é uma tripla (w, c, t) de listas de N booleanos.
    # ---------------------------------------------------------------------------
    def make_vars(N, suf=""):
        w = [Bool(f"w{i}{suf}") for i in range(N)]
        c = [Bool(f"c{i}{suf}") for i in range(N)]
        t = [Bool(f"t{i}{suf}") for i in range(N)]
        return w, c, t


    def flat(state):
        """Estado (w, c, t) -> lista plana de variáveis."""
        w, c, t = state
        return list(w) + list(c) + list(t)


    def init(N, state):
        w, c, t = state
        conds = [] 
        for i in range(N):
            conds.append(Not(w[i]))
            conds.append(Not(c[i]))
            conds.append(t[i] if i== 0 else Not(t[i]))

        return And(conds)


    def error(N, s):
        _, c, _ = s
        return Or([And(c[i], c[j]) for i in range(N) for j in range(i + 1, N)])


    def step(N, cur, nxt, i, regenerar=False):
        """Todas as jogadas possíveis do processo i (com a condição de 'frame')."""
        w, c, t = cur
        w2, c2, t2 = nxt
        j = (i + 1) % N

        def frame(excluir):
            cs = []
            for k in range(N):
                for nome, a, b in (("w", w, w2), ("c", c, c2), ("t", t, t2)):
                    if (nome, k) not in excluir:
                        cs.append(a[k] == b[k])
            return And(cs)

        # 'inativo' = ¬w ∧ ¬c (o testemunho pode estar lá)
        pedir = And(Not(w[i]), Not(c[i]),
                    w2[i], frame({("w", i)}))
        entrar = And(w[i], t[i],
                     Not(w2[i]), c2[i], frame({("w", i), ("c", i)}))
        sair = And(c[i],
                   Not(c2[i]), Not(t2[i]), t2[j],
                   frame({("c", i), ("t", i), ("t", j)}))
        passar = And(Not(w[i]), Not(c[i]), t[i],
                     Not(t2[i]), t2[j], frame({("t", i), ("t", j)}))
        jogadas = [("pedir", pedir), ("entrar", entrar),
                   ("sair", sair), ("passar", passar)]
        if regenerar:
            # variante (alínea 4): à espera e sem testemunho -> cria um testemunho
            regen = And(w[i], Not(t[i]), t2[i], frame({("t", i)}))
            jogadas.append(("regenerar", regen))
        return jogadas


    def trans(N, cur, nxt, regenerar=False):
        return Or([f for i in range(N)
                   for _, f in step(N, cur, nxt, i, regenerar)])

    return (
        And,
        BoolVal,
        Not,
        Or,
        Solver,
        error,
        flat,
        init,
        itpmod,
        make_vars,
        mo,
        pdr_lia,
        sat,
        time,
        trans,
        z3,
    )


@app.function
def mostra_estado(N, m, estado):
    w, c, t = estado
    v = lambda x: bool(m.evaluate(x, model_completion=True))
    return " ".join(
        f"P{i}[{'w' if v(w[i]) else '-'}{'c' if v(c[i]) else '-'}{'t' if v(t[i]) else '-'}]"
        for i in range(N))


@app.cell
def _(Solver, error, init, make_vars, sat, trans):
    # ---------------------------------------------------------------------------
    # BMC (serve de caso base da k-indução e, mais tarde, da alínea 4)
    # ---------------------------------------------------------------------------
    def bmc(N, kmax, regenerar=False):
        """Devolve (k, S, modelo) com o menor k em que há erro, ou None."""
        assert N >= 2
        S = [make_vars(N, f"_{k}") for k in range(kmax + 1)]
        s = Solver()
        s.add(init(N, S[0]))
        for k in range(kmax + 1):
            s.push()
            s.add(error(N, S[k]))
            if s.check() == sat:
                return k, S, s.model()
            s.pop()
            if k < kmax:
                s.add(trans(N, S[k], S[k + 1], regenerar))
        return None

    return (bmc,)


@app.cell
def _(And, BoolVal, Not, Or, Solver, error, flat, make_vars, sat, trans):
    # ---------------------------------------------------------------------------
    # ALÍNEA 2 - k-indução: passo indutivo 
    # ---------------------------------------------------------------------------

    def traco_simples(estados):
        """Exige que todos os estados s_0, ..., s_k sejam distintos entre si."""
        conds = []
        for a in range(len(estados)):
            for b in range(a + 1, len(estados)):
                va, vb = flat(estados[a]), flat(estados[b])
                conds.append(Or([x != y for x, y in zip(va, vb)]))
        return And(conds) if conds else BoolVal(True)




    def kind_passo(N, k,simples=True):
        """k estados seguros consecutivos, de um estado QUALQUER, levam a erro?"""
        S = [make_vars(N, f"_{i}") for i in range(k + 1)]
        s = Solver()
        for i in range(k):
            s.add(trans(N, S[i], S[i + 1]))
            s.add(Not(error(N, S[i])))

        if simples:
            s.add(traco_simples(S))

        s.add(error(N, S[k]))
        r = s.check()
        return r, (s.model() if r == sat else None), S
 
 
    def conta_testemunhos(N, m, estado):
        _, _, t = estado
        return sum(bool(m.evaluate(x, model_completion=True)) for x in t)
 


    return conta_testemunhos, kind_passo


@app.cell
def _(bmc, conta_testemunhos, kind_passo, sat):
    N2 = 3
    print("Caso base:", "sem erro" if bmc(N2, 15) is None else "ERRO")
    for _k in range(1, 11):
        _r, _m, _S = kind_passo(N2, _k)
        print(f"k={_k:2d}: {_r}")
        if _r == sat and _k in (1,2,3):
            for _p in range(_k + 1):
                print(f"   s_{_p}: {mostra_estado(N2, _m, _S[_p])}"
                      f"  (#testemunhos = {conta_testemunhos(N2, _m, _S[_p])})")
    return


@app.cell
def _(itpmod, pdr_lia):
    # ---------------------------------------------------------------------------
    # PARTE 3 - ir buscar o código do professor
    # ---------------------------------------------------------------------------
    _, d_pdr = pdr_lia.app.run()
    _, d_itp = itpmod.app.run()

    # PDR sobre CFA (inteiros), verificador de modelos, contra-exemplo concreto, Spacer
    PDR, CFA, Limite = d_pdr["PDR"], d_pdr["CFA"], d_pdr["Limite"]
    e_modelo, concretiza, spacer_chc = d_pdr["e_modelo"], d_pdr["concretiza"], d_pdr["spacer"]
    # SFOTS, interpolante via CHC, auxiliares
    SFOTS, itp_spacer = d_itp["SFOTS"], d_itp["itp_spacer"]
    subst, iguais, e_unsat = d_itp["subst"], d_itp["iguais"], d_itp["unsat"]
    return (
        CFA,
        Limite,
        PDR,
        SFOTS,
        concretiza,
        e_modelo,
        e_unsat,
        iguais,
        itp_spacer,
        subst,
    )


@app.cell
def _(CFA, SFOTS, error, flat, init, make_vars, trans, z3):
    # ---------------------------------------------------------------------------
    # Adaptadores: o MESMO sistema do anel nos dois formatos do professor
    # ---------------------------------------------------------------------------
    def anel_sfots(N, regenerar=False):
        """Formato do cap4_1_interpolantes_invariantes (variáveis Bool)."""
        nomes = [f"{p}{i}" for p in "wct" for i in range(N)]

        def est(s):
            return tuple([s[f"{p}{i}"] for i in range(N)] for p in "wct")

        return SFOTS({n: z3.BoolSort() for n in nomes},
                     lambda s: init(N, est(s)),
                     lambda s, t: trans(N, est(s), est(t), regenerar),
                     lambda s: error(N, est(s)))



    def anel_cfa(N, regenerar=False):
        """Formato do pdr_lia (CFA com inteiros 0/1): system -> loop -> error."""
        cur, nxt = make_vars(N, ""), make_vars(N, "'")
        nomes = [str(v) for v in flat(cur)]
        X = [z3.Int(n) for n in nomes]
        Xp = [z3.Int(n + "'") for n in nomes]
        sub = [(b, z3.Int(str(b)) == 1) for b in flat(cur) + flat(nxt)]
        dom = z3.And([z3.And(v >= 0, v <= 1) for v in X])
        domp = z3.And([z3.And(v >= 0, v <= 1) for v in Xp])
        I = z3.substitute(init(N, cur), *sub)
        T = z3.substitute(trans(N, cur, nxt, regenerar), *sub)
        E = z3.substitute(error(N, cur), *sub)
        ramos = {("system", "loop"): z3.And(z3.substitute(I, *zip(X, Xp)), domp),
                 ("loop", "loop"): z3.And(dom, T, domp),
                 ("loop", "error"): z3.And(dom, E, z3.And([a == b for a, b in zip(Xp, X)]))}
        return CFA(nomes, ramos, f"anel N={N}" + (" (regenerar)" if regenerar else ""))

    return anel_cfa, anel_sfots


@app.cell
def _(e_unsat, subst, z3):
    # ---------------------------------------------------------------------------
    # Dimensão do invariante + verificação independente (para o SFOTS booleano)
    # ---------------------------------------------------------------------------
    def tamanho(e):
        """Dimensão do invariante = nº de nós do AST."""
        return 1 + sum(tamanho(c) for c in e.children())

    def e_invariante(sf, Inv):
        """Inv sobre as variáveis base. Devolve (I ⇒ Inv, Inv indutivo, Inv ⇒ ¬E)."""
        base = {v: z3.Const(v, s) for v, s in sf.X.items()}
        x0, x1 = sf.clone("P", 0), sf.clone("P", 1)
        i0, i1 = subst(Inv, base, x0), subst(Inv, base, x1)
        return (e_unsat(sf.I(x0), z3.Not(i0)),
                e_unsat(i0, sf.T(x0, x1), z3.Not(i1)),
                e_unsat(i0, sf.E(x0)))

    return e_invariante, tamanho


@app.cell
def _(e_unsat, iguais, itp_spacer, subst, time, z3):
    # ---------------------------------------------------------------------------
    # Algoritmo de interpolantes e invariantes (McMillan), interpolantes via CHC
    #   R_0 = I ;  A = R(x0) ∧ T(x0,x1) ∧ x1 = Y_m ;  B = erro em ≤ m passos de Y_m
    #   C = Itp(Y_m) ;  R := R ∨ C  até  C ⇒ R  (R é então invariante indutivo)
    # ---------------------------------------------------------------------------
    def imc(sf, mmax=10, itp=itp_spacer, prazo=60):
        fim = time.perf_counter() + prazo
        base = {v: z3.Const(v, s) for v, s in sf.X.items()}
        I0 = sf.I(base)
        n_itps = 0
        if not e_unsat(I0, sf.E(base)):
            return dict(res="unsafe", m=0, itps=0, inv=None)
        for m in range(mmax + 1):
            Y = [sf.clone("Y", j) for j in range(m + 1)]
            B = z3.Or([z3.And([sf.E(Y[j])] + [sf.T(Y[i + 1], Y[i]) for i in range(j, m)])
                       for j in range(m + 1)])
            R, primeiro = I0, True
            while True:
                if time.perf_counter() > fim:
                    return dict(res="unknown", m=m, itps=n_itps, inv=None)
                x0, x1 = sf.clone("X", 0), sf.clone("X", 1)
                A = z3.And(subst(R, base, x0), sf.T(x0, x1), iguais(x1, Y[m]))
                if not e_unsat(A, B):
                    if primeiro:        # R = I: traço real de I a E com <= m+1 passos
                        return dict(res="unsafe", m=m, itps=n_itps, inv=None)
                    break               # R sobre-aproximado demais: aumentar m
                C = itp(A, B)
                n_itps += 1
                J = subst(C, Y[m], base)
                if e_unsat(J, z3.Not(R)):
                    return dict(res="safe", m=m, itps=n_itps, inv=z3.simplify(R))
                R, primeiro = z3.simplify(z3.Or(R, J)), False
        return dict(res="unknown", m=mmax, itps=n_itps, inv=None)

    return (imc,)


@app.cell
def _(Limite, PDR, time):
    # PDR do professor + prazo total em segundos (um timeout do z3 não serve:
    # o PDR trataria 'unknown' como 'sem predecessor' e aprenderia lemas falsos)
    class PDRtempo(PDR):
        def __init__(self, S, prazo=60, **kw):
            super().__init__(S, **kw)
            self.fim = time.perf_counter() + prazo

        def tem_predecessor(self, cubo, l, i):
            if time.perf_counter() > self.fim:
                raise Limite
            return super().tem_predecessor(cubo, l, i)

    return (PDRtempo,)


@app.cell
def _(
    PDRtempo,
    anel_cfa,
    anel_sfots,
    e_invariante,
    e_modelo,
    imc,
    tamanho,
    time,
    z3,
):
    # ---------------------------------------------------------------------------
    # Executores com métricas: tempo, iterações, dimensão do invariante, verificação
    # ---------------------------------------------------------------------------
    def corre_pdr(N, regenerar=False, max_N=40, max_passos=5000, prazo=60):
        S = anel_cfa(N, regenerar)
        p = PDRtempo(S, prazo=prazo, max_N=max_N, max_passos=max_passos)
        t0 = time.perf_counter()
        res, w = p.resolve()
        dt = time.perf_counter() - t0
        out = dict(alg="PDR", N=N, res=res, tempo=round(dt, 2),
                   iters=f"N={p.N}, {p.passos} obrig.", tam=None, ok=None, S=S, w=w)
        if res == "sat":
            out["tam"] = tamanho(z3.simplify(w["loop"]))
            out["ok"] = e_modelo(S, w)
        return out

    def corre_imc(N, regenerar=False, mmax=10, prazo=60):
        sf = anel_sfots(N, regenerar)
        t0 = time.perf_counter()
        r = imc(sf, mmax, prazo=prazo)
        dt = time.perf_counter() - t0
        out = dict(alg="IMC", N=N, res=r["res"], tempo=round(dt, 2),
                   iters=f"m={r['m']}, {r['itps']} itps", tam=None, ok=None,
                   inv=r["inv"], sf=sf)
        if r["res"] == "safe":
            out["tam"] = tamanho(r["inv"])
            out["ok"] = all(e_invariante(sf, r["inv"]))
        return out

    def corre_spacer(N, regenerar=False, timeout_ms=20_000):
        S = anel_cfa(N, regenerar)
        P = {l: z3.Function("P_" + l, *[z3.IntSort()] * len(S.X), z3.BoolSort()) for l in S.locais}
        s = z3.SolverFor("HORN")
        s.set("timeout", timeout_ms)
        s.add(z3.ForAll(S.X, P[S.init](*S.X)))
        for (a, b), tau in S.ramos.items():
            s.add(z3.ForAll(S.X + S.Xp, z3.Implies(z3.And(P[a](*S.X), tau), P[b](*S.Xp))))
        s.add(z3.ForAll(S.X, z3.Implies(P[S.error](*S.X), False)))
        t0 = time.perf_counter()
        r = s.check()
        dt = time.perf_counter() - t0
        st = s.statistics()
        niv = {k: st.get_key_value(k) for k in st.keys() if "level" in k.lower() or "depth" in k.lower()}
        out = dict(alg="Spacer", N=N, res=str(r), tempo=round(dt, 2),
                   iters=str(niv) if niv else "-", tam=None, ok=None, inv=None)
        if r == z3.sat:
            m = s.model()
            inv = {l: z3.simplify(m.eval(P[l](*S.X))) for l in S.locais}
            out.update(inv=inv, tam=tamanho(z3.simplify(inv["loop"])), ok=e_modelo(S, inv))
        return out

    return corre_imc, corre_pdr, corre_spacer


@app.cell
def _(corre_imc, corre_pdr, corre_spacer, z3):
    # ---------------------------------------------------------------------------
    # ALÍNEA 3 - segurança com PDR, interpolantes e Spacer (N = 3)
    # ---------------------------------------------------------------------------
    N3 = 3
    r_pdr, r_imc, r_sp = corre_pdr(N3), corre_imc(N3), corre_spacer(N3)
    for _r in (r_pdr, r_imc, r_sp):
        print({k: v for k, v in _r.items() if k in ("alg", "N", "res", "tempo", "iters", "tam", "ok")})
    if r_pdr["res"] == "sat":
        print("\nInvariante do PDR (loop):", z3.simplify(r_pdr["w"]["loop"]))
    if r_imc["inv"] is not None:
        print("\nInvariante do IMC:", r_imc["inv"])
    return


@app.cell
def _(bmc, concretiza, corre_imc, corre_pdr):
    # ---------------------------------------------------------------------------
    # ALÍNEA 4 - variante com regeneração: insegura (PDR, IMC e traço do BMC)
    # ---------------------------------------------------------------------------

    N4 = 2
    p4 = corre_pdr(N4, regenerar=True)
    i4 = corre_imc(N4, regenerar=True)
    print("PDR:", p4["res"], "| IMC:", i4["res"])
    if p4["res"] == "unsat":
        for _linha in concretiza(p4["S"], p4["w"]):
            print("  PDR:", _linha)
    _b = bmc(N4, 10, regenerar=True)
    if _b:
        _k, _S, _m = _b
        print(f"\nBMC: erro ao fim de k={_k} passos")
        for _i in range(_k + 1):
            print(f"  s_{_i}: {mostra_estado(N4, _m, _S[_i])}")
    return


@app.cell
def _(corre_imc, corre_pdr, corre_spacer, mo):
    # ---------------------------------------------------------------------------
    # ALÍNEA 5 - comparação para N crescente (cada algoritmo para ao primeiro
    # resultado que não seja sat/safe; começa pequeno e aumenta o range depois)
    # ---------------------------------------------------------------------------
    _rows, _parados = [], set()
    _campos = ("alg", "N", "res", "tempo", "iters", "tam", "ok")

    for _N in range(2, 6):
        for _f in (corre_pdr, corre_imc, corre_spacer):
            _nome = _f.__name__.replace("corre_", "")
            if _nome in _parados:
                continue
            try:
                _r = _f(_N)
                _linha = {k: _r[k] for k in _campos}
            except Exception as _e:
                _linha = dict(alg=_nome, N=_N, res=f"erro ({_e})", tempo="-",
                              iters="-", tam=None, ok=None)
            _rows.append(_linha)
            if _linha["res"] not in ("sat", "safe"):
                _parados.add(_nome)

    mo.ui.table(_rows, selection=None)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
 
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    # Exercício 1 — Exclusão Mútua num Anel com Testemunho

    ## 1. Modelação como SFOTS Proposicional

    O protocolo com $N$ processos ($N \ge 2$) dispostos num anel orientado é modelado pelo sistema de transição simbolicamente representado $\Sigma = \langle X, I, T, E \rangle$:

    * **Variáveis de Estado ($X$):** Para cada processo $i \in \{0, \dots, N-1\}$, três variáveis booleanas: $w_i$ (*à espera*), $c_i$ (*na secção crítica*) e $t_i$ (*detém o testemunho*). Um estado global tem $3N$ variáveis.
    * **Estado Inicial ($I$):** Todos os processos começam inativos e apenas o processo $0$ possui o testemunho:
      $$I \equiv \bigwedge_{i=0}^{N-1} (\neg w_i \land \neg c_i) \land t_0 \land \bigwedge_{i=1}^{N-1} \neg t_i$$
    * **Relação de Transição ($T$):** Em cada passo, exatamente um processo $i$ executa uma das quatro ações atómicas (mantendo inalteradas as restantes variáveis através da condição de *frame*, com $j = (i+1) \bmod N$):
      1. **Pedir:** $\neg w_i \land \neg c_i \longrightarrow w'_i$
      2. **Entrar:** $w_i \land t_i \longrightarrow \neg w'_i \land c'_i$
      3. **Sair:** $c_i \longrightarrow \neg c'_i \land \neg t'_i \land t'_j$
      4. **Passar:** $\neg w_i \land \neg c_i \land t_i \longrightarrow \neg t'_i \land t'_j$
    * **Condição de Erro ($E$):** Violação da exclusão mútua (dois processos distintos simultaneamente na secção crítica):
      $$E \equiv \bigvee_{0 \le i < j < N} (c_i \land c_j)$$
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 2. Análise da $k$-Indução e Contra-exemplo ao Passo Indutivo

    * **Caso Base (BMC):** Partindo do estado inicial $I(s_0)$, o *Bounded Model Checking* verifica que nenhum estado de erro $E$ é alcançável nos primeiros $k$ passos (`sem erro`).
    * **Falha do Passo Indutivo:** Mesmo impondo **traços simples** (exigindo que todos os estados globais $s_0, \dots, s_k$ sejam distintos entre si), o passo indutivo continua satisfatível (`sat`) para valores pequenos de $k$, devolvendo contra-exemplos onde dois processos acabam por entrar em simultâneo na secção crítica.
    * **Porque é que o contra-exemplo não é acessível:** Como o passo indutivo parte de um estado inicial **arbitrário** $s_0$ (sem a restrição de $I$), o *solver* escolhe configurações inacessíveis: ou com **múltiplos testemunhos simultâneos** no anel (`#testemunhos >= 2`, como em $k=1$ e $k=3$), ou com um processo já na **secção crítica sem possuir testemunho** ($c_i \land \neg t_i$, como em $k=2$). No sistema real, qualquer execução iniciada em $I$ preserva simultaneamente a unicidade do testemunho ($\sum_{i=0}^{N-1} t_i = 1$) e a posse obrigatória na secção crítica ($\bigwedge_i (c_i \implies t_i)$).
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 3. Verificação de Segurança com PDR e Interpolantes (CHCs)

    Para $N = 3$, ambos os métodos provam que o sistema é **seguro** e sintetizam invariantes indutivos:

    1. **PDR (`pdr_lia.py`):** Opera sobre a codificação do sistema como um CFA com variáveis inteiras restritas ao domínio $\{0, 1\}$. Através de bloqueio de estados maus, projeção de modelos (MBP) e generalização de cubos, converge para um invariante indutivo $Inv_{\text{loop}}$ que exclui simultaneamente estados com múltiplos testemunhos e estados de erro.
    2. **Interpolantes e Invariantes (IMC via CHCs):** Aplica o algoritmo de McMillan desenrolando a relação de transição e calculando interpolantes de Craig entre os estados alcançáveis ($A$) e os caminhos para o erro ($B$). Cada interpolante é obtido reduzindo o problema a Cláusulas de Horn Restritas (CHCs) resolvidas pelo motor `Spacer`, acumulando disjunções ($R \leftarrow R \lor J$) até atingir um ponto fixo ($J \implies R$).
    3. **Validação Independente (`ok = True`):** Ambos os invariantes extraídos foram verificados de forma independente (`e_modelo` e `e_invariante`), confirmando que são implicados pelo estado inicial ($I \implies Inv$), fechados sob a relação de transição ($Inv \land T \implies Inv'$) e disjuntos dos estados de erro ($Inv \implies \neg E$).
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 4. Variante com Regeneração de Testemunho

    Ao adicionar a transição `regenerar` ($w_i \land \neg t_i \longrightarrow t'_i$), que permite a um processo à espera sem testemunho criar um novo testemunho, o sistema **deixa de ser seguro**:

    * **Deteção pelos dois algoritmos:** Tanto o **PDR** (`unsat`) como o **IMC** (`unsafe`) identificam a violação da propriedade de exclusão mútua.
    * **Contra-exemplo mínimo obtido com BMC ($N = 2$, $k = 5$ passos):**
      1. **$s_0 \to s_1$ (`P0[--t] P1[w--]`):** $P_1$ pede acesso à secção crítica (`pedir`).
      2. **$s_1 \to s_2$ (`P0[w-t] P1[w--]`):** $P_0$ também pede acesso (`pedir`).
      3. **$s_2 \to s_3$ (`P0[-ct] P1[w--]`):** $P_0$ utiliza o testemunho inicial para entrar na secção crítica (`entrar`).
      4. **$s_3 \to s_4$ (`P0[-ct] P1[w-t]`):** Estando à espera e sem testemunho, $P_1$ ativa `regenerar` e cria um **segundo testemunho** no anel.
      5. **$s_4 \to s_5$ (`P0[-ct] P1[-ct]`):** Com o testemunho regenerado, $P_1$ entra também na secção crítica (`entrar`), atingindo o estado de erro $c_0 \land c_1$.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 5. Comparação de Escalabilidade para $N$ Crescente

    A tabela seguinte compara o desempenho do **PDR** (implementação em Python sobre LIA), do **IMC** (interpolantes via CHCs) e do **Spacer** (motor CHC nativo em C++ do Z3) à medida que o número de processos $N$ aumenta (onde o número de variáveis cresce linearmente com $3N$ e o espaço de estados cresce exponencialmente com $2^{3N}$):

    * **Tempo de execução:** O **Spacer** nativo apresenta os melhores tempos e maior escalabilidade, beneficiando das estruturas de dados otimizadas em C++ do Z3. O **PDR** em Python degrada mais rapidamente com o crescimento de $N$ devido ao custo de invocação repetida do *solver* para generalização literal a literal e eliminação de quantificadores (MBP). O **IMC** situa-se num patamar intermédio/elevado consoante o número de desenrolamentos $m$ e de chamadas CHC necessárias para convergir.
    * **Iterações e dimensão do invariante (`tam`):** O **PDR** e o **Spacer** tendem a produzir invariantes mais compactos (menor número de nós na árvore sintática da fórmula) por generalizarem cláusulas/cubos diretamente a partir dos contra-exemplos à indução, ao passo que o **IMC** constrói fórmulas progressivamente maiores ao acumular disjunções de interpolantes ($R = I \lor J_1 \lor \dots \lor J_n$) ao longo das iterações.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Apoio de LLM:** Utilizou-se um modelo de linguagem para esclarecimento de conceitos e análise do código. O registo da conversação pode ser consultado
    <br>https://claude.ai/chat/0259d09c-d5ca-48c7-bf4f-5829549b8fa3.
    <br>https://gemini.google.com/app/b2d507d55520318a
    """)
    return


if __name__ == "__main__":
    app.run()
