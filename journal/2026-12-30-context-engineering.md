# CE-01 · Context Engineering / Инженерия контекста

[Русский ридер](https://chertogi-razuma-research.kernelpanic888.chatgpt.site/readers/context-engineering/) · [English reader](https://chertogi-razuma-research.kernelpanic888.chatgpt.site/readers/context-engineering/en/) · [Исходник](https://github.com/kernelpanic888/chertogi-razuma-research/blob/main/public/readers/context-engineering/index.html)

Как система может дать 75% верных ответов и пропустить каждое изменение?

Алексей Салкуцан — замысел и синтетические данные Temporal Cutoffs. Лина, ИИ-ассистент, подготовила текст, перевод и интерактивный пример, повторила расчёт. Иллюстрация создана с помощью ИИ.

В журнале L0203 смена даты меняет правильный номер с 363 на 445. В ридере можно воспроизвести оба чтения, скачать скрипты и проверить результаты на 9 600 тестовых запросах. Это проверка правила отбора записей и кэша без генерации ответов языковой моделью.

The reader follows record selection from a dated source to a cached answer. The simulated cache misses all 2,400 required updates when the date is omitted. This does not measure a language model’s memory. The reader includes a reproducible Python example and a working-note template.
