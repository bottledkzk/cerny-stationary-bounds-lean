"""Typeset the Chinese paper and its standalone appendix from their Markdown sources."""

import base64
import os
import re
import shutil
import subprocess
import tempfile
from html import escape
from pathlib import Path


PAPER = Path(__file__).resolve().parent
REPO = PAPER.parent
OUTPUT = REPO / "output" / "pdf"
GITHUB = "https://github.com/bottledkzk/cerny-stationary-bounds-lean/blob/"
PROOF_REVISION = "c2e62f9af1feeb60922d0a0d23369ef52463fa61"
PAGE_BREAK = "<!-- pagebreak -->"


def find_browser():
    override = os.environ.get("PAPER_BROWSER")
    if override:
        return override
    for name in ("google-chrome", "chromium", "chromium-browser", "msedge", "chrome"):
        binary = shutil.which(name)
        if binary:
            return binary
    candidates = [
        Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"),
        Path("/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge"),
    ]
    for key in ("ProgramFiles", "ProgramFiles(x86)", "LOCALAPPDATA"):
        if os.environ.get(key):
            base = Path(os.environ[key])
            candidates.extend((base / "Google/Chrome/Application/chrome.exe",
                               base / "Microsoft/Edge/Application/msedge.exe"))
    for path in candidates:
        if path.is_file():
            return str(path)
    raise SystemExit("Install Chrome, Chromium or Edge, or set PAPER_BROWSER to its executable.")


def convert(markdown):
    result = subprocess.run(
        ["pandoc", "--from=markdown", "--to=html5", "--mathml", "--wrap=none",
         "--fail-if-warnings"],
        input=markdown, encoding="utf-8", stdout=subprocess.PIPE, check=True, cwd=PAPER,
    )
    # Keep closing Chinese punctuation on the same line as an inline MathML expression.
    return re.sub(r'(<math\b[^>]*>.*?</math>)([，。；、：！？]*)',
                  lambda m: f'<span class="math-ending">{m[0]}</span>' if m[2] else m[0],
                  result.stdout, flags=re.DOTALL)


def publication_links(html, full_paper):
    def source_link(match):
        relative = (PAPER / match[1]).resolve().relative_to(REPO)
        if not (REPO / relative).is_file():
            raise FileNotFoundError(relative)
        return f'href="{GITHUB}{PROOF_REVISION}/{relative.as_posix()}"'

    def embedded_figure(match):
        data = base64.b64encode((PAPER / match[1]).read_bytes()).decode("ascii")
        return f'src="data:image/svg+xml;base64,{data}"'

    html = re.sub(r'href="(\.\./[^"]+)"', source_link, html)
    html = re.sub(r'src="(figures/[^"]+\.svg)"', embedded_figure, html)
    html = html.replace('href="parity.md#', 'href="#')
    main_link = "#chapter-1" if full_paper else f"{GITHUB}main/paper/proof.md"
    return html.replace('href="parity.md"', 'href="#appendix-a"').replace(
        'href="proof.md"', f'href="{main_link}"')


def typeset(browser, directory, filename, title, pages, full_paper):
    sections = []
    for anchor, fragment in pages:
        section_id = f' id="{anchor}"' if anchor else ""
        sections.append(f'<section class="paper-page"{section_id}>{fragment}</section>')
    body = publication_links("\n".join(sections), full_paper)
    css = (PAPER / "print.css").read_text(encoding="utf-8")
    html = directory / f"{filename}.html"
    html.write_text(
        f'<!doctype html><html lang="zh-CN"><head><meta charset="utf-8">'
        f'<title>{escape(title)}</title><style>{css}</style></head><body>{body}</body></html>',
        encoding="utf-8",
    )
    pdf = directory / f"{filename}.pdf"
    profile = directory / "browser-profile"
    subprocess.run(
        [browser, "--headless", "--disable-gpu", "--disable-extensions", "--no-first-run",
         "--disable-background-networking", "--no-pdf-header-footer", "--generate-pdf-document-outline",
         f"--user-data-dir={profile}", f"--print-to-pdf={pdf}", html.as_uri()],
        check=True, timeout=120,
    )
    with pdf.open("rb") as stream:
        if stream.read(5) != b"%PDF-":
            raise ValueError(f"Invalid PDF output: {pdf}")
    return pdf


def main():
    if not shutil.which("pandoc"):
        raise SystemExit("Install Pandoc and make it available on PATH.")
    browser = find_browser()
    main_text, references = (PAPER / "proof.md").read_text(encoding="utf-8").split(
        "<!-- appendices -->")
    appendix = (PAPER / "parity.md").read_text(encoding="utf-8").split(PAGE_BREAK)
    # In the combined volume the appendix starts at section A, without a second title page.
    title_end = appendix[0].index("\n## ")
    appendix_section = convert(appendix[0][title_end:])
    appendix_tail = [("", convert(page)) for page in appendix[1:]]
    main_pages = [(f"chapter-{i}", convert(page))
                  for i, page in enumerate(main_text.split(PAGE_BREAK), 1)]
    full_pages = main_pages + [("appendix-a", appendix_section)] + appendix_tail
    full_pages.append(("references", convert(references)))
    standalone = [("appendix-a", convert(appendix[0]))] + appendix_tail

    OUTPUT.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=OUTPUT, prefix=".typeset-") as tmp:
        staging = Path(tmp)
        full = typeset(browser, staging, "cerny-stationary-bounds",
                       "同步自动机的平稳权重与复位词长度", full_pages, True)
        annex = typeset(browser, staging, "cerny-parity-appendix",
                        "奇权状态对与复位词长度的技术附录", standalone, False)
        for pdf in (full, annex):
            final = OUTPUT / pdf.name
            pdf.replace(final)
            print(final.relative_to(REPO))


if __name__ == "__main__":
    main()
