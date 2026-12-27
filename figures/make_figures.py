"""Draws the figures (SVG), in English and in French. Python 3, no library.   python3 make_figures.py"""
INK, SOFT, LINE, BG = "#1f2a36", "#5b6876", "#d9dee4", "#ffffff"
BLUE, ORANGE, GREEN, RED = "#2563a8", "#d4691e", "#2f8557", "#b3372f"
TINT = {BLUE: "#e4eef8", ORANGE: "#fbeadd", GREEN: "#e2f1e8", RED: "#f8e3e1"}
FONT = 'font-family="system-ui, -apple-system, Segoe UI, Helvetica, Arial, sans-serif"'


class Svg:
    def __init__(self, w, h, title):
        self.w, self.h, self.b = w, h, []
        self.title = title
    def add(self, s):
        self.b.append(s)
    def text(self, x, y, s, size=17, fill=INK, anchor="middle", weight=400, extra=""):
        self.add('<text x="%.1f" y="%.1f" font-size="%s" fill="%s" text-anchor="%s" font-weight="%s" %s>%s</text>'
                 % (x, y, size, fill, anchor, weight, extra, s))
    def rect(self, x, y, w, h, fill="none", stroke="none", r=8, sw=1.5, extra=""):
        self.add('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" rx="%s" fill="%s" stroke="%s" stroke-width="%s" %s/>'
                 % (x, y, w, h, r, fill, stroke, sw, extra))
    def path(self, d, stroke=INK, sw=2, fill="none", extra=""):
        self.add('<path d="%s" fill="%s" stroke="%s" stroke-width="%s" stroke-linecap="round" stroke-linejoin="round" %s/>'
                 % (d, fill, stroke, sw, extra))
    def line(self, x1, y1, x2, y2, stroke=INK, sw=2, extra=""):
        self.path("M%.1f %.1fL%.1f %.1f" % (x1, y1, x2, y2), stroke, sw, "none", extra)
    def save(self, name):
        heads = "".join('<marker id="a%s" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="4.6" markerHeight="4.6" '
                        'orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" fill="%s"/></marker>' % (c[1:], c)
                        for c in (INK, SOFT, BLUE, ORANGE, GREEN, RED))
        with open(name, "w", encoding="utf-8") as f:
            f.write('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" role="img" %s><title>%s</title><defs>%s</defs>'
                    % (self.w, self.h, FONT, self.title, heads))
            f.write('<rect width="%d" height="%d" rx="14" fill="%s"/>' % (self.w, self.h, BG) + "\n".join(self.b) + "</svg>\n")


def arrow(c):
    return 'marker-end="url(#a%s)"' % c[1:]


# ---------------------------------------------------------------- the two knots
def crossings(a):
    """Regular continued fraction [a1, a2, ...]: twists between strands 2-3, then 1-2, then 2-3... Alternating."""
    return [(1 if i % 2 == 0 else 0) for i, n in enumerate(a) for _ in range(n)]

def draw_knot(s, a, x0, y0, step, gap, color):
    cs = crossings(a)
    y = [y0 + gap * k for k in range(4)]
    n = len(cs)
    x1 = x0 + step * n
    W = 5
    def strand(d, over):
        if over:
            s.path(d, BG, W + 9, extra='style="stroke-linecap:butt"')
        s.path(d, color, W)
    # the ends: 1-2 and 3-4 are joined on both sides
    for k in (0, 2):
        r = gap / 2
        s.path("M%.1f %.1fA%.1f %.1f 0 0 0 %.1f %.1f" % (x0, y[k], r, r, x0, y[k + 1]), color, W)
        s.path("M%.1f %.1fA%.1f %.1f 0 0 1 %.1f %.1f" % (x1, y[k], r, r, x1, y[k + 1]), color, W)
    for i, c in enumerate(cs):
        a0, b0 = x0 + step * i, x0 + step * (i + 1)
        m = (a0 + b0) / 2
        for k in range(4):
            if k not in (c, c + 1):
                s.line(a0, y[k], b0, y[k], color, W)
        down = "M%.1f %.1fC%.1f %.1f %.1f %.1f %.1f %.1f" % (a0, y[c], m, y[c], m, y[c + 1], b0, y[c + 1])
        up = "M%.1f %.1fC%.1f %.1f %.1f %.1f %.1f %.1f" % (a0, y[c + 1], m, y[c + 1], m, y[c], b0, y[c])
        first, second = (down, up) if c == 1 else (up, down)
        strand(first, False)
        strand(second, True)
    # number of crossings of each twist
    i = 0
    for j, t in enumerate(a):
        xa, xb = x0 + step * i + 4, x0 + step * (i + t) - 4
        yy = y[3] + 30
        s.path("M%.1f %.1fv6H%.1fv-6" % (xa, yy - 12, xb), SOFT, 1.5)
        s.text((xa + xb) / 2, yy + 14, str(t), 17, SOFT)
        i += t

def knots(L, name):
    s = Svg(960, 560, L["k_title"])
    s.text(480, 42, L["k_title"], 23, INK, weight=650)
    draw_knot(s, [5, 2, 4, 1, 1, 2, 3], 66, 84, 46, 34, BLUE)
    draw_knot(s, [4, 1, 4, 3, 2, 1, 3], 66, 292, 46, 34, ORANGE)
    s.text(66, 252, "943/173", 20, BLUE, "start", 650)
    s.text(894, 252, "943/173 = 5 + 1/(2 + 1/(4 + 1/(1 + 1/(1 + 1/(2 + 1/3)))))", 15, SOFT, "end")
    s.text(66, 460, "943/196", 20, ORANGE, "start", 650)
    s.text(894, 460, "943/196 = 4 + 1/(1 + 1/(4 + 1/(3 + 1/(2 + 1/(1 + 1/3)))))", 15, SOFT, "end")
    s.line(66, 484, 894, 484, LINE, 1.5)
    s.text(480, 514, L["k_same"], 17, INK, weight=600)
    s.text(480, 540, "1, −3, 8, −17, 31, −49, 71, −91, 108, −117, 115, −104, 85, −63, 41, −23, 11, −4, 1", 15, SOFT)
    s.save(name)


# ---------------------------------------------------------------- the two moves
def blocks(s, x, y, items, h=46):
    for kind, label, w in items:
        if kind == "t":
            s.line(x, y + h / 2, x + w, y + h / 2, SOFT, 3)
            s.add('<circle cx="%.1f" cy="%.1f" r="13" fill="%s" stroke="%s" stroke-width="1.5"/>' % (x + w / 2, y + h / 2, BG, SOFT))
            s.text(x + w / 2, y + h / 2 + 5, label, 14, SOFT)
        else:
            s.rect(x, y, w, h, TINT[kind], kind, 9, 2)
            s.text(x + w / 2, y + h / 2 + 6, label, 18, kind, weight=600)
        x += w
    return x

def moves(L, name):
    s = Svg(960, 640, L["m_title"])
    s.text(480, 42, L["m_title"], 23, INK, weight=650)
    def frame(y, h, title, sub):
        s.rect(30, y, 900, h, "none", LINE, 12, 1.5)
        s.text(54, y + 32, title, 18, INK, "start", 650)
        s.text(54, y + 57, sub, 15.5, SOFT, "start")
    A, B, C = ("k", BLUE), ("k", ORANGE), ("k", GREEN)
    frame(66, 236, L["m1"], L["m1s"])
    wA, wB, wC, t = 150, 110, 190, 64
    x0 = (960 - (wA + wB + wC + 2 * t)) / 2
    blocks(s, x0, 146, [(BLUE, "A", wA), ("t", "2", t), (ORANGE, "B", wB), ("t", "5", t), (GREEN, "C", wC)])
    blocks(s, x0, 236, [(GREEN, "C", wC), ("t", "5", t), (ORANGE, "B", wB), ("t", "2", t), (BLUE, "A", wA)])
    X = 960 - 170
    s.path("M%d 172C%d 190 %d 236 %d 254" % (x0 - 12, x0 - 44, x0 - 44, x0 - 14), SOFT, 2.2, extra=arrow(SOFT))
    frame(322, 236, L["m2"], L["m2s"])
    w, t = 190, 64
    x0 = (960 - (3 * w + 2 * t)) / 2
    blocks(s, x0, 402, [(BLUE, "n , 1 , −n", w), ("t", "2", t), (BLUE, "n , 0 , −n", w), ("t", "5", t), (BLUE, "n , 3 , −n", w)])
    blocks(s, x0, 492, [(ORANGE, "n* , 1 , −n*", w), ("t", "2", t), (ORANGE, "n* , 0 , −n*", w), ("t", "5", t), (ORANGE, "n* , 3 , −n*", w)])
    s.path("M%d 428C%d 446 %d 492 %d 510" % (x0 - 12, x0 - 44, x0 - 44, x0 - 14), SOFT, 2.2, extra=arrow(SOFT))
    s.text(480, 596, L["m_foot"], 16, INK)
    s.text(480, 620, L["m_foot2"], 16, INK)
    s.save(name)


# ---------------------------------------------------------------- the walk
def walk(seq, l):
    """Runs of T between two letters S. A state is None for (0 : 1) or x for (1 : x)."""
    S = lambda x: 0 if x is None else None if x == 0 else -pow(x, -1, l) % l
    x, runs = S(None), []
    for n in seq:
        runs.append((x, n))
        x = S(x if x is None else (x + n) % l)
    assert x is None
    return runs

def ruler(s, y, l, marks, label=True, x0=150, dx=33):
    for m in marks:
        s.rect(x0 + dx * m + 3, y - 15, dx - 6, 30, "#fff0b8", "#caa117", 6, 1.5)
    s.line(x0, y, x0 + dx * (l - 1), y, LINE, 2)
    for k in range(l):
        s.add('<circle cx="%.1f" cy="%.1f" r="3" fill="%s"/>' % (x0 + dx * k, y, SOFT))
        if label:
            s.text(x0 + dx * k, y - 24, str(k), 13.5, SOFT)

def parity(L, name):
    l, marks = 23, (11, 21)
    knots_ = [("943/173", [6, 2, 6, 3, 2, 4], BLUE), ("943/196", [5, 6, 2, 2, 4, 4], ORANGE)]
    s = Svg(960, 760, L["p_title"])
    s.text(480, 42, L["p_title"], 23, INK, weight=650)
    s.text(480, 70, L["p_sub"], 16, SOFT)
    y = 122
    x0, dx = 150, 33
    for kn, seq, col in knots_:
        s.text(30, y - 2, kn, 20, col, "start", 650)
        for k in range(l):
            s.text(x0 + dx * k, y - 2, str(k), 13.5, SOFT)
        y -= 14
        total = 0
        for i, (x, n) in enumerate(walk(seq, l)):
            y += 38
            ruler(s, y, l, marks, False)
            s.text(118, y + 5, "%d %s" % (n, L["steps"]), 14.5, SOFT, "end")
            c = 0
            if x is None:
                s.text(x0 + dx * 11, y - 4, L["rest"], 14, SOFT)
            else:
                pos, left = x, n
                while left:
                    go = min(left, l - pos)
                    end = pos + go
                    c += sum(1 for m in marks if pos <= m < end)
                    if end == l:                       # 22 -> 0: leave on the right, come back on the left
                        s.line(x0 + dx * pos, y, x0 + dx * 22 + 26, y, col, 4)
                        if left == go:
                            s.add('<circle cx="%.1f" cy="%.1f" r="7" fill="%s"/>' % (x0, y, col))
                        else:
                            s.line(x0 - 24, y, x0, y, col, 4)
                    else:
                        s.line(x0 + dx * pos, y, x0 + dx * end - 5, y, col, 4, arrow(col))
                    pos, left = end % l, left - go
                s.add('<circle cx="%.1f" cy="%.1f" r="6" fill="%s" stroke="%s" stroke-width="3"/>' % (x0 + dx * x, y, BG, col))
            total += c
            s.text(932, y + 6, str(c) if c else "·", 18, INK if c else SOFT, "end", 650 if c else 400)
        y += 40
        s.text(932, y, "%s %d : %s" % (L["total"], total, L["odd"] if total % 2 else L["even"]), 18, col, "end", 650)
        y += 66
    s.h = int(y - 14)
    s.save(name)


# ---------------------------------------------------------------- the plan of the proof
def plan(L, name):
    s = Svg(960, 620, L["f_title"])
    s.text(480, 42, L["f_title"], 23, INK, weight=650)
    def box(x, y, w, h, col, lines):
        s.rect(x, y, w, h, TINT[col], col, 10, 2)
        for i, t in enumerate(lines):
            s.text(x + w / 2, y + h / 2 + 6 + 23 * (i - (len(lines) - 1) / 2), t, 16.5, INK, weight=650 if i == 0 else 400)
    box(230, 70, 500, 64, BLUE, L["f1"])
    s.line(480, 134, 480, 160, SOFT, 2.2, arrow(SOFT))
    box(230, 164, 500, 64, BLUE, L["f2"])
    s.path("M480 228V246H250V270", SOFT, 2.2, extra=arrow(SOFT))
    s.path("M480 228V246H710V270", SOFT, 2.2, extra=arrow(SOFT))
    box(50, 274, 400, 64, ORANGE, L["f3"])
    box(510, 274, 400, 64, ORANGE, L["f4"])
    s.line(250, 338, 250, 362, SOFT, 2.2, arrow(SOFT))
    s.line(710, 338, 710, 362, SOFT, 2.2, arrow(SOFT))
    box(50, 366, 400, 88, ORANGE, L["f5"])
    box(510, 366, 400, 88, ORANGE, L["f6"])
    s.line(250, 454, 250, 478, SOFT, 2.2, arrow(SOFT))
    s.line(710, 454, 710, 478, SOFT, 2.2, arrow(SOFT))
    box(50, 482, 400, 64, RED, L["f7"])
    box(510, 482, 400, 64, RED, L["f8"])
    s.text(480, 588, L["f9"], 18, INK, weight=650)
    s.save(name)


EN = dict(
    k_title="Two different knots with the same Jones polynomial", k_same="Both have the same Jones polynomial, with coefficients:",
    m_title="The two moves of Lawrence and Rosenstein",
    m1="Move 1: put the pieces in the opposite order (Theorem 7.10)",
    m1s="The pieces A, B, C are not turned over. They must be “pivoting” together. Circles are twists.",
    m2="Move 2: replace n by n* everywhere, on the spot (Theorem 6.8)",
    m2s="All the blocks are built from one sequence n. The sequence n* is n, reversed, with the signs changed.",
    m_foot="Both moves keep the Jones polynomial. Conjecture 7.13 says that they explain every case",
    m_foot2="where two rational knots have the same Jones polynomial.",
    p_title="Count the marked steps: odd or even?", p_sub="Each line is one run of steps to the right, on 23 positions (after 22 comes 0). Two steps are marked.",
    steps="steps", rest="outside the ruler: nothing to count", total="Total", odd="odd", even="even",
    f_title="Plan of the proof",
    f1=["Same Jones polynomial, different knots", "943/173 and 943/196: exact computation"],
    f2=["No third knot has this polynomial", "so one single move would have to join them"],
    f3=["Suppose it is move 1", "943 = 23 × 41"], f4=["Suppose it is move 2", "with a sequence n"],
    f5=["Every piece has a numerator", "that is a multiple of 23 (or all of 41).", "Then the order cannot change a parity."],
    f6=["Then n itself gives a small knot,", "with determinant 23 or 41,", "and one of four precise polynomials."],
    f7=["The parities are different", "one is odd, the other is even"], f8=["No such knot exists", "all 62 fractions were checked"],
    f9="Neither move works: the conjecture is false.")
FR = dict(
    k_title="Deux nœuds différents, un même polynôme de Jones", k_same="Les deux ont le même polynôme de Jones, de coefficients :",
    m_title="Les deux coups de Lawrence et Rosenstein",
    m1="Coup 1 : remettre les morceaux dans l’ordre inverse (théorème 7.10)",
    m1s="Les morceaux A, B, C ne sont pas retournés. Ils doivent être « pivotants » entre eux. Les ronds sont des torsions.",
    m2="Coup 2 : remplacer n par n* partout, sur place (théorème 6.8)",
    m2s="Tous les blocs sont faits avec une même suite n. La suite n* est n lue à l’envers, avec les signes changés.",
    m_foot="Les deux coups gardent le polynôme de Jones. La conjecture 7.13 dit qu’ils expliquent tous les cas",
    m_foot2="où deux nœuds rationnels ont le même polynôme de Jones.",
    p_title="Compter les passages marqués : pair ou impair ?", p_sub="Chaque ligne est une série de pas vers la droite, sur 23 positions (après 22 vient 0). Deux passages sont marqués.",
    steps="pas", rest="hors de la règle : rien à compter", total="Total", odd="impair", even="pair",
    f_title="Plan de la preuve",
    f1=["Même polynôme de Jones, nœuds différents", "943/173 et 943/196 : calcul exact"],
    f2=["Aucun troisième nœud n’a ce polynôme", "donc un seul coup devrait les relier"],
    f3=["Supposons que ce soit le coup 1", "943 = 23 × 41"], f4=["Supposons que ce soit le coup 2", "avec une suite n"],
    f5=["Chaque morceau a un numérateur", "multiple de 23 (ou tous de 41).", "L’ordre ne peut alors pas changer une parité."],
    f6=["Alors n donne lui-même un petit nœud,", "de déterminant 23 ou 41,", "avec un polynôme précis parmi quatre."],
    f7=["Les parités sont différentes", "l’une est impaire, l’autre est paire"], f8=["Ce nœud n’existe pas", "les 62 fractions ont été vérifiées"],
    f9="Aucun des deux coups ne marche : la conjecture est fausse.")
if __name__ == "__main__":
    for L, e in ((EN, ""), (FR, "_fr")):
        knots(L, "knots%s.svg" % e)
        moves(L, "moves%s.svg" % e)
        parity(L, "parity%s.svg" % e)
        plan(L, "plan%s.svg" % e)
