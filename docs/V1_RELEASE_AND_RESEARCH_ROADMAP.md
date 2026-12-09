# Hodge Varsayımı — İki Yollu Yol Haritası: GitHub v1.0 Yayın Planı (Seçenek A) & Özgün Araştırma Hattı (Seçenek B)

> **Durum ve Amaç:** Bu belge, kullanıcının isteği üzerine **kalıcı karar noktası** olarak kaydedilmiştir.
> - Aktif araştırma **Seçenek B (`DefectAlgebra` + Açık Milenyum Sınırı)** üzerinden ilerlerken,
> - Kullanıcı herhangi bir aşamada *"Duraklayalım, Seçenek A'ya / GitHub v1.0 planına geçelim"* dediğinde doğrudan aşağıdaki **Seçenek A** adımları tamamlanıp proje temiz bir **v1.0** sürümüyle GitHub'da yayınlanacaktır.

---

## 0. Doğrulanmış Güncel Taban (Faz 0–47 Tamamlandı)

Son tam çekirdek doğrulaması (`.\scripts\check.ps1 -StrictNoSorry`, kayıt: `logs/runs/test_20261203_233915.log`):

| Metrik | Doğrulanmış Değer |
|---|---|
| Lean 4 + Mathlib4 Sürümü | `leanprover/lean4:v4.37.0-rc1` (Mathlib4 değiştirilmeden) |
| Taranan Lean Kaynak Dosyası | **145 dosya** |
| Toplam Kod Satırı (LOC) | **282.291 satır** |
| Kanıtlanmış Teorem / Lemma | **4.931** |
| Çekirdek `#print axioms` Raporu | **1.584** (+ 4 sıfır-aksiyom `decide` = **1.588**) |
| Kullanılan Aksiyomlar | Yalnızca standart `[propext, Classical.choice, Quot.sound]` |
| `sorry` / `admit` / özel `axiom` / `opaque` / uyarı | **0** |
| Resmi Hedef (Sıfır Serbest Alan) | `HodgeConjecture.Statement.ClayMillenniumHodgeConjecture` |

### Faz 47 Sonu İtibarıyla Koşulsuz Kanıtlanmış Başlıca Aileler
- Tüm $d \le 3$ düzgün projektif çeşitler (nokta, eğri, yüzey, 3-katlı) ve tüm boyutlarda $p \in \{0, 1, d-1, d\}$ (koşulsuz Lefschetz $(1,1)$ + Hard Lefschetz + Bertini).
- Tam boyut/eşboyut ana denkliği: $\mathrm{ClayMillenniumHodgeConjecture} \iff \mathrm{EvenDimMiddleHodgeConjecture}$ ($d = 2m \ge 4, p = m$), Lefschetz-B'siz coniveau-1 kapatması ve tüm çift boyutlarda polarizasyon-bağımsız `unpolarizedPhantomSubspace`.
- Tüm boyutlarda koşulsuz $X \times T_{\mathrm{HT}}$ (`IsHodgeTateVariety` monoidi: $\mathbb{P}^r$, $b_1 = p_g = 0$ yüzeyler, çarpımlar, patlatmalar), 4-katlı ve 5-katlılarda koşulsuz pürüzsüz patlatma/birasyonel zincir değişmezliği, tüm tek-yönlü (`uniruled`) 4-katlılar.
- Tüm boyutlarda ($n \ge 1$) her eliptik eğri için $E^n$ ve buna izogen her Abelyen $n$-katlı (Faz 47B); tüm karma 4-katlı eliptik çarpımları $E_0 \times E_1 \times E_2 \times E_3$ ve izogenleri (Tate–Imai–Murasaki, 5 izogeni bölünümü, Faz 47C).
- Yüzey çarpımları $S_1 \times S_2$: $p_g(S_1) = 0$ (keyfî $b_1$), jenerik $K3 \times K3$, tekil/CM $K3 \times K3$ (skaler-olmayan otomorfizmalı), $h^{2,0} = 1$ aşkın basitlik + farklı Picard sayılı (`dim T₁ ≠ dim T₂`) tüm $K3 \times S$ çiftleri (Faz 46B, 47D).
- Özgün `HodgeConjecture/DefectAlgebra/` teorisi (Faz 41, 44D, 45A, 46A, 47A): `ConiveauStarAlgebra`, hayalet idempotenti $e_{\mathrm{Ph}} = z_{\mathrm{Ph}} + e_{\mathrm{br}}$, 4-blok Peirce, Artin–Wedderburn, von Neumann çift komütantı, Reynolds ortalaması, tam köşe Morita eşdeğerliği, Künneth tensör formülü ve çok-katmanlı coniveau spektral kulesi.
- Yardımcı yerel çok-çekirdekli doğrulamalı arama sistemi: `python_tests/hodge_hunter/` (Weil 4-katlısı + Fermat $d \in \{30, 42, 60, 78\}$ motorları, bağımsız `fractions.Fraction` doğrulayıcı, SQLite WAL, çevrimdışı web kontrol paneli).

---

## 1. SEÇENEK A — Duraklama & GitHub v1.0 Yayın Planı (Klasik Sınır Kapatma)

> **Tetikleme Koşulu:** Kullanıcı herhangi bir noktada açık araştırmaya ara verip mevcut büyük Lean 4 biçimselleştirmesini dünya standartlarında eksiksiz bir açık kaynak **v1.0** sürümü olarak GitHub'da yayınlamak isterse, aşağıdaki **2–3 son klasik faz + yayın paketi** sırayla uygulanır.

### Adım A1 — Düzgün Kübik 4-Katlılar (Zucker 1977)
- **Hedef Teorem:** Her düzgün kübik 4-katlı $X_3 \subset \mathbb{P}^5$ için koşulsuz `SatisfiesClayHodgeConjecture 4` (ve `DefectAlgebra(X_3) = 0`).
- **Matematiksel Yol:** $X_3$ üzerindeki doğruların Fano 4-katlısı $F(X_3)$ ve evrensel doğru yazışması $P \subset F(X_3) \times X_3$ (veya tekil hiperdüzlem kesiti / kübik 3-katlı orta Jacobian + normal fonksiyon / coniveau-1 $N^1 H^4(X_3) = H^4(X_3)$) aracılığıyla tüm $H^{2,2}(X_3, \mathbb{Q})$ sınıflarının cebirselliği; ayrıca $X_3 \times T_{\mathrm{HT}}$ ve 4-/5-/6-katlı patlatma zincirleri.
- **Kapanan Klasik Sınır:** $h^{4,0} = 0$ ama rasyonel/tek-yönlü olmayan (veya rasyonelliği açık olan) en ünlü 4-katlı ailesi.

### Adım A2 — Genel Abelyen 4-Katlı Sınıflaması (Weil Tipi Hariç Tam Kapatma)
- **Hedef Teorem:** Moonen–Zarhin (1995/1999), Tankeev, Ribet ve Schoen / van Geemen–Izadi çizgisinde **Weil tipi dışındaki tüm Abelyen 4-katlılar** için koşulsuz `SatisfiesClayHodgeConjecture 4`.
- **Kapsam (İzogeni & Endomorfizma Sınıflaması):**
  - $\mathrm{End}^0(A)$ Albert sınıflamasına göre basit Abelyen 4-katlılarda Mumford–Tate grubunun $H^4(A, \mathbb{Q})$ üzerinde $H^2(A, \mathbb{Q})^{\wedge 2}$ (Lefschetz halkası) tarafından üretildiği tüm durumlar ($\mathrm{End}^0(A) = \mathbb{Q}$, gerçel karesel / kuaterniyonik vb. Weil-dışı tipler),
  - Basit olmayan tüm bölünmeler ($A \sim E \times B^3$, $A \sim S_1 \times S_2$ Abelyen yüzey çarpımları, $A \sim E_0 \times E_1 \times B^2$ — Faz 47C'deki $E_0 \times E_1 \times E_2 \times E_3$ üstüne genişletme),
  - Açık kalan tek Abelyen 4-katlı çekirdeğinin **tam olarak sanal karesel $K = \mathbb{Q}(\sqrt{-d})$ ve bölünmüş imza $(2,2)$ Weil tipi Abelyen 4-katlıları** olduğunun resmi Lean 4 sınıflama teoremi olarak tescili.

### Adım A3 — Eşit Picard Sayılı $K3 \times K3$ için Mukai / Buskin / Huybrechts Demet-Moduli Köprüsü
- **Hedef Teorem:** İki K3 yüzeyi $S_1, S_2$ arasında rasyonel Hodge izometrisi $\varphi : T(S_1)_{\mathbb{Q}} \xrightarrow{\sim} T(S_2)_{\mathbb{Q}}$ (eşit Picard sayısı $\rho(S_1) = \rho(S_2)$ ve $\dim T(S_1) = \dim T(S_2)$ durumu) bulunduğunda, bu izometrinin grafik sınıfının cebirsel olması ve dolayısıyla $S_1 \times S_2$ için `SatisfiesClayHodgeConjecture 4` sağlanması.
- **Matematiksel Yol:** Mukai vektörleri ve düzgün projektif K3 demet moduli uzayları $M_H(v)$ üzerinde evrensel / yarı-evrensel demet Chern karakteri $\mathrm{ch}(\mathcal{E})$ ile rasyonel Hodge izometrilerinin (Buskin 2019, Huybrechts 2019) cebirsel yazışmalarla üretilmesi.
- **Kapanan Klasik Sınır:** Faz 46B ve 47D'de kapatılan farklı-Picard / jenerik / CM durumları tamamlanarak K3 yüzey çarpımlarında bilinen modern literatür sınırının kapatılması.

### Adım A4 — GitHub v1.0 Yayın & Kalite Kontrol Listesi
Yayın öncesi yapılacak mekanik ve bilimsel paketleme:
1. **Son Doğrulama Kapısı:** `.\scripts\check.ps1` (`-StrictNoSorry`) → `EXIT 0`, `0` hata, `0` uyarı, `0` `sorry`/`admit`/özel `axiom`/`opaque`, tüm yeni teoremler `HodgeConjecture.lean` ve `Tests/AxiomCheck.lean` içine bağlı.
2. **Belge Senkronizasyonu:**
   - `README.md` (güncel dosya sayısı, LOC, teorem sayısı, `#print axioms` sayısı, faz tablosu ve dürüst kapsam beyanı — Faz 25 verisi güncel Faz 47+ / v1.0 verisiyle yenilenir),
   - `docs/ARCHITECTURE.md` ve `docs/LITERATURE.md` (yeni modüller ve kaynakça),
   - `AUDIT_REPORT.md` (v1.0 denetim özeti),
   - `docs/hodge_progress_dashboard.html` (son faz verisiyle senkronize),
   - İsteğe bağlı: `python_tests/hodge_hunter/` için kısa kullanım dokümantasyonu (çalışma veritabanı `*.sqlite3` ve `*.lock` dosyalarının `.gitignore`'a eklenerek temiz depo bırakılması).
3. **Dürüst Bilimsel Sınır Beyanı:** Bu sürümün Milenyum probleminin tam kanıtı/çürütmesi olmadığı; aksine **sıfır serbest alanlı resmi Clay ifadesi üzerinde modern literatürün neredeyse tüm klasik 4-katlı ve yüksek boyutlu sınırlarını sıfır `sorry` ile doğrulayan ve geriye kalan açık sınırları (Weil 4-katlıları, Fermat $d \in \{42, 60, 78\}$, genel $h^{4,0} > 0$ hiperyüzeyler) kesin biçimde izole eden bir v1.0 araştırma platformu** olduğu açıkça vurgulanır.
4. **Git & GitHub Sürümü:** Temiz `git status` kontrolü, `v1.0.0` etiketi (`git tag -a v1.0.0`) ve GitHub Release notları.

---

## 2. SEÇENEK B — Aktif Özgün Araştırma Hattı (Faz 48+: `DefectAlgebra` + Açık Duvarları Aşma)

> **Temel Felsefe:** Faz 41–47'de kurulan `ConiveauStarAlgebra` sabit bir $X$ üzerindeki tek-dereceli lineer cebir çemberini tamamladı. Özgün bir ilerleme (açık bir sınıfta yeni kanıt veya karşıt örnek duvarı) için `DefectAlgebra` çerçevesini **eksik geometrik mekanizmayı yakalayacak asgari yeni yapılarla** şu 3 eksende yükseltiyoruz:

### Eksen B1 — `DeformationDefectAlgebra` (Deformasyon Engeli İdeali)
- **Hedef:** Özel lif $A_0 = E^4$ (Faz 46C'de `DefectAlgebra(E^4) = 0` koşulsuz kanıtlandı!) üzerinden genel Weil 4-katlısı $A_t$'ye giden 1-parametreli aileyi incelemek.
- **Yeni Yapı / Teorem Hedefi:** Kodaira–Spencer / Buchweitz–Flenner yarı-düzenlilik haritası $\sigma$ ve 1./2. mertebe engel haritası $\mathrm{ob}$'yi doğrudan `ConiveauStarAlgebra` üzerine taşıyıp **deformasyon hayalet engelini** ($\mathrm{im}(\mathrm{ob}) / \ker(\sigma)$) tanımlamak; $A_0 = E^4$'ten çıkan hangi cebirsel döngü/demetlerin $A_t$'ye taşındığını ve $e_{\mathrm{Ph}}(A_t)$'nin deformasyon altında tam olarak nerede doğduğunu yakalamak.

### Eksen B2 — `MukaiChernDefectAlgebra` (Çok-Dereceli $K_0(X) + \mathrm{ch} + \psi^k + \mathrm{HRR}$)
- **Hedef:** Mevcut tek-dereceli `ConiveauStarAlgebra`'nın kör olduğu **saf hayalet modelini (`purePhantomScalarModel`) kıran** asgari ek yapıyı (dereceli kohomoloji halkası $H^{2\bullet}(X, \mathbb{Q})$, cup çarpımı, Adams $\psi^k$, Mukai eşleşmesi $\langle -, - \rangle_{\mathrm{Mukai}}$ ve HRR tam sayılık koşulu $\chi(E, F) \in \mathbb{Z}$) tanımlamak.
- **Bağlantı:** `python_tests/hodge_hunter/engine_weil.py` ve `verifier.py` ile eşgüdümlü olarak $\chi(E,E) < 0$, $\mathrm{ch}_2 \neq 0$, $\ker(\sigma) = 0$ profilinin varlık/yokluk sınırını daraltmak (Markman sekant engeli).

### Eksen B3 — Geometrik $z_{\mathrm{Ph}} \to e_{\mathrm{br}}$ Köprüleme Yasası & Fermat Süper-Sert Cephesi
- **Hedef:** Faz 47A'da soyut düzeyde kanıtlanan **`matrix2_tensor_purePhantom_bridgeable_witness`** olgusunu (tek başına saf merkezî hayalet $z_{\mathrm{Ph}}$ taşıyan bir sistemin, köprülenebilir bir faktörle tensörlenince hayaletinin köprülenebilir $e_{\mathrm{br}}$ kısmına geçmesi) gerçek geometrik çeşitlerde test etmek.
- **Somut Hedefler:**
  - Fermat $d = 30$ Aoki sınıfı `(1, 7, 15, 20, 20, 27)` için ağırlıklı-Fano kaçışının tam geometrik cebirselliği,
  - Fermat $d = 42, 60, 78$ ultra-sert 17 açık yörüngesinde `engine_fermat.py` bulgularının (yeni yazışma veya yeni NO-GO bölümü duvarı) Lean 4'e terfi ettirilmesi.

---

## 3. Hızlı Karar Özeti

| Karar | Ne Zaman Seçilir? | İlk Adım |
|---|---|---|
| **Seçenek A (v1.0 GitHub Yayını)** | *"Duraklayıp klasik teoremleri tamamlayalım ve GitHub'da yayınlayalım"* dendiğinde | Adım A1: Düzgün Kübik 4-Katlılar (Zucker 1977) → A2 → A3 → A4 |
| **Seçenek B (Faz 48+ Özgün Araştırma)** | *"Özgün `DefectAlgebra` + açık Milenyum cephesinden devam edelim"* dendiğinde | Faz 48 Planı: `DeformationDefectAlgebra` + `MukaiChernDefectAlgebra` (+ `Hodge Hunter` çıktıları) |
