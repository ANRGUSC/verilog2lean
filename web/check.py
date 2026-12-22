from pathlib import Path
from playwright.sync_api import sync_playwright
import shutil, subprocess

page = Path(__file__).with_name("index.html").resolve()
query = "(set-logic" + page.read_text().split("(set-logic")[1].split("</pre>")[0]
for q, expected in [(query, 'sat'), (query.replace('((_ zero_extend 1) (bvadd a b))', '(bvadd ((_ zero_extend 1) a) ((_ zero_extend 1) b))'), 'unsat')]:
    assert subprocess.check_output(['z3','-in'],input=q,text=True).strip()==expected
with sync_playwright() as p:
    browser = p.chromium.launch(executable_path=shutil.which("google-chrome") or shutil.which("chromium"))
    for width in [360, 1440]:
        t=browser.new_page(viewport={"width":width,"height":860})
        errors=[]
        t.on("pageerror",lambda e:errors.append(str(e)))
        t.goto(page.as_uri())
        assert t.locator('figure').count()==5
        assert '6 counterexamples' in t.inner_text('#score')
        for a in range(4):
            for b in range(4):
                t.click(f'#pair{a}{b}')
                assert t.inner_text('#bits').endswith(f'{(a+b)%4:02b}')
        t.select_option('#hw','3')
        assert '16 of 16' in t.inner_text('#score')
        t.select_option('#hw','2')
        t.select_option('#spec','mod')
        assert '16 of 16' in t.inner_text('#score')
        t.click('#overflow')
        assert 'Mismatch' in t.inner_text('#compare')
        t.click('#early')
        assert 'Equal' in t.inner_text('#compare')
        for button in t.locator('#stages button').all():
            button.click()
            assert button.get_attribute('aria-pressed')=='true'
        t.press('#depth','ArrowRight')
        assert 'Violation' in t.inner_text('#result')
        t.click('#correct')
        assert 'current count 0' in t.inner_text('#result')
        t.press('#depth','End')
        assert t.evaluate('document.documentElement.scrollWidth <= innerWidth')
        assert not errors,errors
        t.close()
    browser.close()
